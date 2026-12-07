package com.apex.xlr8pro

import android.Manifest
import android.annotation.SuppressLint
import android.content.BroadcastReceiver
import android.content.Context
import android.content.Intent
import android.content.IntentFilter
import android.content.pm.PackageManager
import android.graphics.Bitmap
import android.graphics.BitmapShader
import android.graphics.BlurMaskFilter
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.LinearGradient
import android.graphics.Paint
import android.graphics.Path
import android.graphics.RadialGradient
import android.graphics.RectF
import android.graphics.Shader
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.graphics.drawable.LayerDrawable
import android.graphics.drawable.ShapeDrawable
import android.graphics.drawable.shapes.RectShape
import android.hardware.Sensor
import android.hardware.SensorEvent
import android.hardware.SensorEventListener
import android.hardware.SensorManager
import android.net.ConnectivityManager
import android.net.Network
import android.net.NetworkCapabilities
import android.net.NetworkRequest
import android.net.wifi.WifiManager
import android.net.wifi.WifiNetworkSpecifier
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.os.VibrationEffect
import android.os.Vibrator
import android.provider.Settings
import android.view.Gravity
import android.view.MotionEvent
import android.view.Surface
import android.view.View
import android.view.WindowInsets
import android.view.WindowInsetsController
import android.view.WindowManager
import android.widget.Button
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.TextView
import androidx.appcompat.app.AppCompatActivity
import androidx.core.app.ActivityCompat
import androidx.core.content.ContextCompat
import java.net.DatagramPacket
import java.net.DatagramSocket
import java.net.InetAddress
import java.util.Locale
import java.util.concurrent.Executors
import kotlin.math.abs
import kotlin.math.atan2
import kotlin.math.cos
import kotlin.math.min
import kotlin.math.pow
import kotlin.math.sign
import kotlin.math.sin
import kotlin.math.sqrt

class MainActivity : AppCompatActivity(), SensorEventListener {

    companion object {
        private const val TARGET_IP = "192.168.4.1"
        private const val TARGET_PORT = 80
        private const val TARGET_SSID = "team_apex"
        private const val TARGET_PASS = "apexteam"
        private const val SEND_INTERVAL_MS = 50L
        private const val PERMISSION_REQ_CODE = 101

        // Tilt steering calibration constants
        private const val TILT_DEADZONE_DEG = 2.0f
        private const val STEER_EXPO = 1.30f

        // Touch steering wheel calibration constants
        private const val WHEEL_DEADZONE_DEG = 4.5f
        private const val WHEEL_EXPO = 1.35f
    }

    @Volatile private var throttleState = 0
    @Volatile private var steeringValue = 0.0f
    @Volatile private var isConnected = false
    @Volatile private var isEmergencyStopped = false
    @Volatile private var isTouchMode = false

    // Sensitivity profile: 0 = LOW, 1 = MED (Default), 2 = HIGH
    private var sensitivityLevel = 1

    // Tilt calibration state
    @Volatile private var lastRawTiltDeg = 0.0f
    @Volatile private var tiltZeroOffsetDeg = 0.0f

    private var udpSocket: DatagramSocket? = null
    private var boundNetwork: Network? = null
    private var networkCallback: ConnectivityManager.NetworkCallback? = null
    private val netExecutor = Executors.newSingleThreadExecutor()
    private val loopHandler = Handler(Looper.getMainLooper())

    private lateinit var sensorManager: SensorManager
    private var accelerometer: Sensor? = null
    private var filteredSteering = 0.0f

    private lateinit var statusLedView: GlowingLedView
    private lateinit var statusText: TextView
    private lateinit var qualityText: TextView
    private lateinit var signalBarsView: SignalBarsView
    private lateinit var ssidText: TextView
    private lateinit var steeringGauge: SteeringTelemetryGauge
    private lateinit var estopBtn: EmergencyStopView
    private lateinit var sensBtn: Button
    private lateinit var zeroCalBtn: Button
    private lateinit var modeBtn: Button
    private lateinit var connectBtn: Button
    private lateinit var disconnectBtn: Button

    // Mode 1 (Tilt) views
    private lateinit var tiltControlsContainer: LinearLayout
    private lateinit var reverseBtn: RacingPedalView
    private lateinit var accelBtn: RacingPedalView

    // Mode 2 (Touch Left Pedals: Brake Left, Accel Right + Large Right Steering Wheel) views
    private lateinit var touchControlsContainer: LinearLayout
    private lateinit var touchReverseBtn: RacingPedalView
    private lateinit var touchAccelBtn: RacingPedalView
    private lateinit var touchSteerPad: TouchSteeringPadView

    private fun dp(value: Int): Int = (value * resources.displayMetrics.density).toInt()
    private fun dpF(value: Float): Float = value * resources.displayMetrics.density

    private val screenOffReceiver = object : BroadcastReceiver() {
        override fun onReceive(context: Context?, intent: Intent?) {
            if (intent?.action == Intent.ACTION_SCREEN_OFF) {
                triggerImmediateNeutral("SCREEN OFF")
            }
        }
    }

    private val controlRunnable = object : Runnable {
        override fun run() {
            if (isConnected && !isEmergencyStopped) {
                val gx = throttleState
                val gy = steeringValue
                val packetStr = String.format(Locale.US, "%d,%+.1f,0", gx, gy)
                sendUdpPacket(String.format(Locale.US, "%d,%.1f,0", gx, gy))
                updateTelemetryUI(packetStr)
            } else if (!isConnected) {
                sendUdpPacket("0,0,0")
            }
            loopHandler.postDelayed(this, SEND_INTERVAL_MS)
        }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)

        sensorManager = getSystemService(Context.SENSOR_SERVICE) as SensorManager
        accelerometer = sensorManager.getDefaultSensor(Sensor.TYPE_ACCELEROMETER)

        buildRacingCockpitUI()
        enableImmersiveMode()
        requestRequiredPermissions()

        registerReceiver(screenOffReceiver, IntentFilter(Intent.ACTION_SCREEN_OFF))
        loopHandler.post(controlRunnable)
    }

    @SuppressLint("ClickableViewAccessibility")
    private fun buildRacingCockpitUI() {
        val root = FrameLayout(this).apply {
            background = createCarbonCockpitBackground()
        }

        val cockpitBezel = CockpitFrameView(this).apply {
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
        }
        root.addView(cockpitBezel)

        val mainLayout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dp(12), dp(8), dp(12), dp(10))
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
        }

        // ==========================================
        // 1. TOP HUD BAR (WITH E-STOP & SENSITIVITY)
        // ==========================================
        val topBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            background = createGlassHudPanel("#0E141D", "#253447", dpF(12f))
            setPadding(dp(12), dp(6), dp(12), dp(6))
            elevation = 10f
        }

        val titleCol = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 0.95f)
        }
        val brandRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }
        val accentStripe = View(this).apply {
            layoutParams = LinearLayout.LayoutParams(dp(4), dp(24)).apply { rightMargin = dp(6) }
            background = GradientDrawable(
                GradientDrawable.Orientation.TOP_BOTTOM,
                intArrayOf(Color.parseColor("#00E5FF"), Color.parseColor("#00FF88"))
            ).apply { cornerRadius = dpF(2f) }
        }
        val titleStack = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
        }
        val titleText = TextView(this).apply {
            text = "APEX"
            setTextColor(Color.parseColor("#E6EEF8"))
            textSize = 17f
            letterSpacing = 0.14f
            typeface = Typeface.create(Typeface.DEFAULT_BOLD, Typeface.ITALIC)
        }
        ssidText = TextView(this).apply {
            text = "$TARGET_IP:$TARGET_PORT"
            setTextColor(Color.parseColor("#00E5FF"))
            textSize = 8f
            typeface = Typeface.MONOSPACE
        }
        titleStack.addView(titleText)
        titleStack.addView(ssidText)
        brandRow.addView(accentStripe)
        brandRow.addView(titleStack)
        titleCol.addView(brandRow)

        val statusCol = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1.0f)
        }
        val statusRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER
        }
        statusLedView = GlowingLedView(this).apply {
            layoutParams = LinearLayout.LayoutParams(dp(20), dp(20)).apply { rightMargin = dp(4) }
        }
        statusText = TextView(this).apply {
            text = "DISCONNECTED"
            setTextColor(Color.parseColor("#FF2A3C"))
            textSize = 11f
            letterSpacing = 0.05f
            typeface = Typeface.DEFAULT_BOLD
        }
        signalBarsView = SignalBarsView(this).apply {
            layoutParams = LinearLayout.LayoutParams(dp(28), dp(16)).apply { leftMargin = dp(5) }
        }
        statusRow.addView(statusLedView)
        statusRow.addView(statusText)
        statusRow.addView(signalBarsView)

        qualityText = TextView(this).apply {
            text = "SIGNAL: -- | $TARGET_SSID"
            setTextColor(Color.parseColor("#8FA3B8"))
            textSize = 8f
            typeface = Typeface.MONOSPACE
        }
        statusCol.addView(statusRow)
        statusCol.addView(qualityText)

        estopBtn = EmergencyStopView(this).apply {
            layoutParams = LinearLayout.LayoutParams(dp(94), dp(36)).apply {
                leftMargin = dp(6)
                rightMargin = dp(6)
            }
            setOnClickListener { triggerEmergencyStop() }
        }

        val btnCol = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.END
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1.65f)
        }
        sensBtn = createHudButton("SENS: MED", "#B388FF", "#1E1633", "#120D21", "#B388FF", dp(6)) {
            cycleSensitivity()
        }
        zeroCalBtn = createHudButton("ZERO", "#FFAB00", "#2B2112", "#1A140B", "#FFAB00", dp(6)) {
            calibrateZeroCenter()
        }
        modeBtn = createHudButton("TILT", "#00E5FF", "#132634", "#0B1620", "#00E5FF", dp(6)) {
            toggleControlMode()
        }
        connectBtn = createHudButton("CONNECT", "#04140B", "#00FF88", "#00B85C", "#80FFCC", dp(6)) {
            connectToApexWifi()
        }
        disconnectBtn = createHudButton("OFF", "#D8E2EE", "#283242", "#161C26", "#4A5973", 0) {
            disconnectFromCar()
        }

        btnCol.addView(sensBtn)
        btnCol.addView(zeroCalBtn)
        btnCol.addView(modeBtn)
        btnCol.addView(connectBtn)
        btnCol.addView(disconnectBtn)

        topBar.addView(titleCol)
        topBar.addView(statusCol)
        topBar.addView(estopBtn)
        topBar.addView(btnCol)
        mainLayout.addView(topBar)

        // ==========================================
        // 2. LOWER COCKPIT STAGE
        // ==========================================
        val cockpitStage = FrameLayout(this).apply {
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                0,
                1f
            ).apply { topMargin = dp(6) }
        }

        steeringGauge = SteeringTelemetryGauge(this).apply {
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                dp(168),
                Gravity.TOP or Gravity.CENTER_HORIZONTAL
            )
        }
        cockpitStage.addView(steeringGauge)

        // ==========================================
        // MODE 1: WIDE-STANCE TILT PEDALS
        // ==========================================
        tiltControlsContainer = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.BOTTOM
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.WRAP_CONTENT,
                Gravity.BOTTOM
            )
        }

        reverseBtn = RacingPedalView(
            context = this,
            pedalType = PedalType.BRAKE,
            mainLabel = "BRAKE / REV",
            subLabel = "GX -10",
            accentColor = Color.parseColor("#FF9100")
        ).apply {
            layoutParams = LinearLayout.LayoutParams(0, dp(148), 1f)
            setOnTouchListener { _, event -> handlePedalTouch(event, -10, this) }
        }

        val tiltCenterSpacer = View(this).apply {
            layoutParams = LinearLayout.LayoutParams(0, dp(1), 1.35f)
        }

        accelBtn = RacingPedalView(
            context = this,
            pedalType = PedalType.ACCELERATOR,
            mainLabel = "ACCELERATOR",
            subLabel = "GX +10",
            accentColor = Color.parseColor("#00FF88")
        ).apply {
            layoutParams = LinearLayout.LayoutParams(0, dp(158), 1f)
            setOnTouchListener { _, event -> handlePedalTouch(event, 10, this) }
        }

        tiltControlsContainer.addView(reverseBtn)
        tiltControlsContainer.addView(tiltCenterSpacer)
        tiltControlsContainer.addView(accelBtn)
        cockpitStage.addView(tiltControlsContainer)

        // ==========================================
        // MODE 2: ERGONOMIC DRIVER COCKPIT
        // Left: Brake (Left) + Accelerator (Right)
        // Right: Oversized Dr. Driving GT Steering Wheel
        // ==========================================
        touchControlsContainer = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.BOTTOM
            visibility = View.GONE
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.WRAP_CONTENT,
                Gravity.BOTTOM
            )
        }

        val leftPedalGroup = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.BOTTOM
            layoutParams = LinearLayout.LayoutParams(0, dp(168), 0.92f)
        }

        touchReverseBtn = RacingPedalView(
            context = this,
            pedalType = PedalType.BRAKE,
            mainLabel = "BRAKE",
            subLabel = "GX -10",
            accentColor = Color.parseColor("#FF9100")
        ).apply {
            layoutParams = LinearLayout.LayoutParams(0, dp(142), 0.88f).apply {
                rightMargin = dp(8)
            }
            setOnTouchListener { _, event -> handlePedalTouch(event, -10, this) }
        }

        touchAccelBtn = RacingPedalView(
            context = this,
            pedalType = PedalType.ACCELERATOR,
            mainLabel = "ACCEL",
            subLabel = "GX +10",
            accentColor = Color.parseColor("#00FF88")
        ).apply {
            layoutParams = LinearLayout.LayoutParams(0, dp(168), 1.12f)
            setOnTouchListener { _, event -> handlePedalTouch(event, 10, this) }
        }

        leftPedalGroup.addView(touchReverseBtn)
        leftPedalGroup.addView(touchAccelBtn)

        val centerConsoleGap = View(this).apply {
            layoutParams = LinearLayout.LayoutParams(0, dp(1), 0.16f)
        }

        val rightWheelBay = FrameLayout(this).apply {
            layoutParams = LinearLayout.LayoutParams(0, dp(208), 0.96f)
        }

        touchSteerPad = TouchSteeringPadView(this).apply {
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT,
                Gravity.CENTER or Gravity.BOTTOM
            )
            onSteerChanged = { physicalSteer, visualWheelSteer ->
                if (isTouchMode) {
                    steeringValue = physicalSteer
                    steeringGauge.updateSteering(visualWheelSteer)
                }
            }
        }
        rightWheelBay.addView(touchSteerPad)

        touchControlsContainer.addView(leftPedalGroup)
        touchControlsContainer.addView(centerConsoleGap)
        touchControlsContainer.addView(rightWheelBay)
        cockpitStage.addView(touchControlsContainer)

        mainLayout.addView(cockpitStage)
        root.addView(mainLayout)
        setContentView(root)
    }

    private fun createHudButton(
        label: String,
        textHex: String,
        topHex: String,
        botHex: String,
        strokeHex: String,
        rightMarginPx: Int,
        onClick: () -> Unit
    ): Button {
        return Button(this).apply {
            text = label
            setTextColor(Color.parseColor(textHex))
            textSize = 9.5f
            letterSpacing = 0.04f
            typeface = Typeface.DEFAULT_BOLD
            background = createMetallicButtonDrawable(topHex, botHex, strokeHex, dpF(9f))
            setPadding(dp(9), dp(2), dp(9), dp(2))
            minHeight = 0
            minimumHeight = 0
            minWidth = 0
            minimumWidth = 0
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                dp(34)
            ).apply { rightMargin = rightMarginPx }
            setOnClickListener { onClick() }
        }
    }

    private fun cycleSensitivity() {
        sensitivityLevel = (sensitivityLevel + 1) % 3
        val (label, maxWheelDeg) = when (sensitivityLevel) {
            0 -> "SENS: LOW" to 125f
            1 -> "SENS: MED" to 95f
            else -> "SENS: HIGH" to 70f
        }
        sensBtn.text = label
        touchSteerPad.maxLockDeg = maxWheelDeg
        vibratePulse(35)
        steeringGauge.updateTxReadout(
            "$label (LOCK ${maxWheelDeg.toInt()}°)",
            Color.parseColor("#B388FF")
        )
    }

    private fun getActiveMaxTiltDeg(): Float {
        return when (sensitivityLevel) {
            0 -> 32.0f
            1 -> 24.0f
            else -> 17.0f
        }
    }

    private fun calibrateZeroCenter() {
        if (isTouchMode) {
            touchSteerPad.resetCenter()
            steeringValue = 0f
            steeringGauge.updateSteering(0f)
        } else {
            tiltZeroOffsetDeg = lastRawTiltDeg
            filteredSteering = 0f
            steeringValue = 0f
            steeringGauge.updateSteering(0f)
        }
        vibratePulse(45)
        steeringGauge.updateTxReadout(
            String.format(Locale.US, "ZERO SET (%+.1f°)", tiltZeroOffsetDeg),
            Color.parseColor("#FFAB00")
        )
    }

    private fun handlePedalTouch(event: MotionEvent, targetThrottle: Int, view: RacingPedalView): Boolean {
        return when (event.action) {
            MotionEvent.ACTION_DOWN -> {
                isEmergencyStopped = false
                throttleState = targetThrottle
                view.isPressedState = true
                vibratePulse(30)
                true
            }
            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                throttleState = 0
                view.isPressedState = false
                sendUdpPacket(String.format(Locale.US, "0,%.1f,0", steeringValue))
                true
            }
            else -> false
        }
    }

    private fun toggleControlMode() {
        isTouchMode = !isTouchMode

        throttleState = 0
        steeringValue = 0f
        filteredSteering = 0f
        reverseBtn.isPressedState = false
        accelBtn.isPressedState = false
        touchReverseBtn.isPressedState = false
        touchAccelBtn.isPressedState = false
        touchSteerPad.resetCenter()
        steeringGauge.updateSteering(0f)
        steeringGauge.updateTxReadout("TX // 0,0.0,0", Color.parseColor("#E0F7FA"))
        sendUdpPacket("0,0.0,0")
        vibratePulse(40)

        if (isTouchMode) {
            modeBtn.text = "TOUCH"
            modeBtn.setTextColor(Color.parseColor("#00FF88"))
            modeBtn.background = createMetallicButtonDrawable("#122B22", "#091812", "#00FF88", dpF(9f))
            zeroCalBtn.visibility = View.GONE
            tiltControlsContainer.visibility = View.GONE
            touchControlsContainer.visibility = View.VISIBLE
        } else {
            modeBtn.text = "TILT"
            modeBtn.setTextColor(Color.parseColor("#00E5FF"))
            modeBtn.background = createMetallicButtonDrawable("#132634", "#0B1620", "#00E5FF", dpF(9f))
            zeroCalBtn.visibility = View.VISIBLE
            touchControlsContainer.visibility = View.GONE
            tiltControlsContainer.visibility = View.VISIBLE
        }
    }

    private fun connectToApexWifi() {
        isEmergencyStopped = false
        val cm = getSystemService(Context.CONNECTIVITY_SERVICE) as ConnectivityManager

        val currentSsid = getCurrentWifiSsid()
        if (currentSsid == TARGET_SSID) {
            bindActiveWifiDirectly(cm)
            return
        }

        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            statusText.text = "CONNECTING..."
            statusText.setTextColor(Color.parseColor("#FFD600"))
            qualityText.text = "REQUESTING: $TARGET_SSID"

            val specifier = WifiNetworkSpecifier.Builder()
                .setSsid(TARGET_SSID)
                .setWpa2Passphrase(TARGET_PASS)
                .build()

            val request = NetworkRequest.Builder()
                .addTransportType(NetworkCapabilities.TRANSPORT_WIFI)
                .removeCapability(NetworkCapabilities.NET_CAPABILITY_INTERNET)
                .setNetworkSpecifier(specifier)
                .build()

            networkCallback?.let {
                try { cm.unregisterNetworkCallback(it) } catch (_: Exception) {}
            }

            networkCallback = object : ConnectivityManager.NetworkCallback() {
                override fun onAvailable(network: Network) {
                    boundNetwork = network
                    cm.bindProcessToNetwork(network)
                    setupUdpSocket(network)
                    runOnUiThread {
                        isConnected = true
                        updateConnectionUI(true, TARGET_SSID)
                    }
                }

                override fun onLost(network: Network) {
                    handleNetworkLost()
                }

                override fun onUnavailable() {
                    runOnUiThread {
                        isConnected = false
                        updateConnectionUI(false, "AP NOT FOUND")
                    }
                }
            }
            cm.requestNetwork(request, networkCallback!!)
        } else {
            startActivity(Intent(Settings.ACTION_WIFI_SETTINGS))
        }
    }

    private fun bindActiveWifiDirectly(cm: ConnectivityManager) {
        val request = NetworkRequest.Builder()
            .addTransportType(NetworkCapabilities.TRANSPORT_WIFI)
            .build()

        networkCallback?.let {
            try { cm.unregisterNetworkCallback(it) } catch (_: Exception) {}
        }

        networkCallback = object : ConnectivityManager.NetworkCallback() {
            override fun onAvailable(network: Network) {
                boundNetwork = network
                cm.bindProcessToNetwork(network)
                setupUdpSocket(network)
                runOnUiThread {
                    isConnected = true
                    updateConnectionUI(true, TARGET_SSID)
                }
            }

            override fun onLost(network: Network) {
                handleNetworkLost()
            }
        }
        cm.registerNetworkCallback(request, networkCallback!!)

        netExecutor.execute {
            try {
                if (udpSocket == null) {
                    udpSocket = DatagramSocket().apply { broadcast = true }
                }
            } catch (_: Exception) {}
        }
        isConnected = true
        updateConnectionUI(true, TARGET_SSID)
    }

    private fun setupUdpSocket(network: Network) {
        netExecutor.execute {
            try {
                udpSocket?.close()
                val socket = DatagramSocket()
                socket.broadcast = true
                network.bindSocket(socket)
                udpSocket = socket
            } catch (e: Exception) {
                e.printStackTrace()
            }
        }
    }

    private fun disconnectFromCar() {
        throttleState = 0
        isConnected = false
        sendUdpPacket("0,0,0")
        sendUdpPacket("0,0,0")

        val cm = getSystemService(Context.CONNECTIVITY_SERVICE) as ConnectivityManager
        cm.bindProcessToNetwork(null)
        networkCallback?.let {
            try { cm.unregisterNetworkCallback(it) } catch (_: Exception) {}
        }
        networkCallback = null
        boundNetwork = null

        netExecutor.execute {
            try { udpSocket?.close() } catch (_: Exception) {}
            udpSocket = null
        }
        updateConnectionUI(false, getCurrentWifiSsid())
    }

    private fun handleNetworkLost() {
        throttleState = 0
        isConnected = false
        repeat(5) { sendUdpPacket("0,0,0") }
        runOnUiThread {
            updateConnectionUI(false, "LINK LOST")
        }
    }

    private fun triggerEmergencyStop() {
        isEmergencyStopped = true
        throttleState = 0
        reverseBtn.isPressedState = false
        accelBtn.isPressedState = false
        touchReverseBtn.isPressedState = false
        touchAccelBtn.isPressedState = false
        estopBtn.pulseTrigger()
        vibratePulse(180)
        steeringGauge.updateTxReadout("E-STOP // 0,0,0", Color.parseColor("#FF5252"))

        netExecutor.execute {
            repeat(20) {
                sendUdpPacketSync("0,0,0")
                try { Thread.sleep(10) } catch (_: Exception) {}
            }
        }
    }

    private fun triggerImmediateNeutral(reason: String) {
        throttleState = 0
        netExecutor.execute {
            repeat(5) {
                sendUdpPacketSync("0,0,0")
            }
        }
        runOnUiThread {
            steeringGauge.updateTxReadout("SAFE STOP ($reason)", Color.parseColor("#FFAB00"))
        }
    }

    private fun sendUdpPacket(payload: String) {
        netExecutor.execute {
            sendUdpPacketSync(payload)
        }
    }

    @Synchronized
    private fun sendUdpPacketSync(payload: String) {
        try {
            val socket = udpSocket ?: DatagramSocket().also { udpSocket = it }
            val data = payload.toByteArray(Charsets.UTF_8)
            val address = InetAddress.getByName(TARGET_IP)
            val packet = DatagramPacket(data, data.size, address, TARGET_PORT)
            socket.send(packet)
        } catch (_: Exception) {
        }
    }

    override fun onSensorChanged(event: SensorEvent?) {
        if (isTouchMode) return
        if (event?.sensor?.type != Sensor.TYPE_ACCELEROMETER) return

        val x = event.values[0]
        val y = event.values[1]
        val z = event.values[2]

        val rotation = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            display?.rotation ?: Surface.ROTATION_90
        } else {
            @Suppress("DEPRECATION")
            windowManager.defaultDisplay.rotation
        }

        val lateralG = if (rotation == Surface.ROTATION_270) -y else y
        val norm = sqrt(x * x + y * y + z * z).coerceAtLeast(0.1f)
        val rawTiltDeg = Math.toDegrees(atan2(lateralG.toDouble(), norm.toDouble())).toFloat()
        lastRawTiltDeg = rawTiltDeg

        val calibratedDeg = rawTiltDeg - tiltZeroOffsetDeg
        val absDeg = abs(calibratedDeg)
        val maxTilt = getActiveMaxTiltDeg()

        val visualTargetSteer = if (absDeg <= TILT_DEADZONE_DEG) {
            0.0f
        } else {
            val effectiveRatio = ((absDeg - TILT_DEADZONE_DEG) / (maxTilt - TILT_DEADZONE_DEG))
                .coerceIn(0.0f, 1.0f)
            val curvedRatio = effectiveRatio.pow(STEER_EXPO)
            sign(calibratedDeg) * curvedRatio * 10.0f
        }

        val deltaSteer = abs(visualTargetSteer - filteredSteering)
        val alpha = if (deltaSteer > 3.5f) 0.55f else 0.32f
        filteredSteering += alpha * (visualTargetSteer - filteredSteering)

        val quantizedVisual = (Math.round(filteredSteering * 10f) / 10f)
        val finalVisual = if (abs(quantizedVisual) < 0.2f) 0.0f else quantizedVisual

        steeringValue = if (finalVisual == 0.0f) 0.0f else -finalVisual
        steeringGauge.updateSteering(finalVisual)
    }

    override fun onAccuracyChanged(sensor: Sensor?, accuracy: Int) {}

    override fun onResume() {
        super.onResume()
        enableImmersiveMode()
        accelerometer?.let {
            sensorManager.registerListener(this, it, SensorManager.SENSOR_DELAY_GAME)
        }
        refreshSignalQuality()
    }

    override fun onPause() {
        super.onPause()
        sensorManager.unregisterListener(this)
        triggerImmediateNeutral("MINIMIZED")
    }

    override fun onStop() {
        super.onStop()
        triggerImmediateNeutral("STOPPED")
    }

    override fun onDestroy() {
        triggerImmediateNeutral("CLOSED")
        loopHandler.removeCallbacks(controlRunnable)
        try { unregisterReceiver(screenOffReceiver) } catch (_: Exception) {}
        disconnectFromCar()
        netExecutor.shutdownNow()
        super.onDestroy()
    }

    private fun updateConnectionUI(connected: Boolean, info: String) {
        statusLedView.setConnectedState(connected)
        if (connected) {
            statusText.text = "CONNECTED"
            statusText.setTextColor(Color.parseColor("#00FF88"))
        } else {
            statusText.text = "DISCONNECTED"
            statusText.setTextColor(Color.parseColor("#FF2A3C"))
        }
        refreshSignalQuality(info)
    }

    private fun refreshSignalQuality(overrideInfo: String? = null) {
        val wifiManager = applicationContext.getSystemService(Context.WIFI_SERVICE) as WifiManager
        @Suppress("DEPRECATION")
        val wifiInfo = wifiManager.connectionInfo
        val rssi = wifiInfo?.rssi ?: -127
        val ssid = overrideInfo ?: getCurrentWifiSsid()

        val (bars, qualityLabel) = when {
            rssi >= -55 -> 4 to "$rssi dBm"
            rssi >= -67 -> 3 to "$rssi dBm"
            rssi >= -78 -> 2 to "$rssi dBm"
            rssi > -120 -> 1 to "$rssi dBm"
            else -> 0 to "NO LINK"
        }
        signalBarsView.setSignalBars(bars)
        qualityText.text = "$qualityLabel | $ssid"
    }

    private fun getCurrentWifiSsid(): String {
        val wifiManager = applicationContext.getSystemService(Context.WIFI_SERVICE) as WifiManager
        @Suppress("DEPRECATION")
        val rawSsid = wifiManager.connectionInfo?.ssid ?: return "UNKNOWN"
        return rawSsid.removePrefix("\"").removeSuffix("\"")
    }

    private fun updateTelemetryUI(packet: String) {
        val color = when {
            throttleState > 0 -> Color.parseColor("#00FF88")
            throttleState < 0 -> Color.parseColor("#FFAB00")
            else -> Color.parseColor("#E6F4FF")
        }
        steeringGauge.updateTxReadout("TX // $packet", color)
        if (System.currentTimeMillis() % 1000 < 60) {
            refreshSignalQuality()
        }
    }

    private fun enableImmersiveMode() {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            window.insetsController?.let {
                it.hide(WindowInsets.Type.statusBars() or WindowInsets.Type.navigationBars())
                it.systemBarsBehavior = WindowInsetsController.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE
            }
        } else {
            @Suppress("DEPRECATION")
            window.decorView.systemUiVisibility = (
                View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY
                    or View.SYSTEM_UI_FLAG_FULLSCREEN
                    or View.SYSTEM_UI_FLAG_HIDE_NAVIGATION
                    or View.SYSTEM_UI_FLAG_LAYOUT_STABLE
                    or View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION
                    or View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN
            )
        }
    }

    private fun requestRequiredPermissions() {
        val perms = mutableListOf(
            Manifest.permission.ACCESS_FINE_LOCATION,
            Manifest.permission.ACCESS_COARSE_LOCATION
        )
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
            perms.add(Manifest.permission.NEARBY_WIFI_DEVICES)
        }
        val missing = perms.filter {
            ContextCompat.checkSelfPermission(this, it) != PackageManager.PERMISSION_GRANTED
        }
        if (missing.isNotEmpty()) {
            ActivityCompat.requestPermissions(this, missing.toTypedArray(), PERMISSION_REQ_CODE)
        }
    }

    private fun vibratePulse(ms: Long) {
        @Suppress("DEPRECATION")
        val v = getSystemService(Context.VIBRATOR_SERVICE) as Vibrator
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
            v.vibrate(VibrationEffect.createOneShot(ms, VibrationEffect.DEFAULT_AMPLITUDE))
        } else {
            @Suppress("DEPRECATION")
            v.vibrate(ms)
        }
    }

    private fun createCarbonCockpitBackground(): LayerDrawable {
        val tile = 24
        val bitmap = Bitmap.createBitmap(tile, tile, Bitmap.Config.ARGB_8888)
        val canvas = Canvas(bitmap)

        val basePaint = Paint().apply { color = Color.parseColor("#0A0D12") }
        val lightFiber = Paint().apply { color = Color.parseColor("#181E28") }
        val midFiber = Paint().apply { color = Color.parseColor("#11161E") }
        val highlightEdge = Paint().apply {
            color = Color.parseColor("#222B3A")
            strokeWidth = 1.2f
        }

        canvas.drawRect(0f, 0f, tile.toFloat(), tile.toFloat(), basePaint)
        canvas.drawRect(0f, 0f, tile / 2f, tile / 2f, lightFiber)
        canvas.drawRect(tile / 2f, tile / 2f, tile.toFloat(), tile.toFloat(), lightFiber)
        canvas.drawRect(tile / 2f, 0f, tile.toFloat(), tile / 2f, midFiber)
        canvas.drawLine(0f, 0f, tile / 2f, 0f, highlightEdge)
        canvas.drawLine(tile / 2f, tile / 2f, tile.toFloat(), tile / 2f, highlightEdge)

        val carbonLayer = ShapeDrawable(RectShape()).apply {
            paint.shader = BitmapShader(bitmap, Shader.TileMode.REPEAT, Shader.TileMode.REPEAT)
        }

        val vignetteLayer = GradientDrawable(
            GradientDrawable.Orientation.TOP_BOTTOM,
            intArrayOf(
                Color.parseColor("#2600E5FF"),
                Color.parseColor("#0D0A0D12"),
                Color.parseColor("#CC05070A")
            )
        )

        return LayerDrawable(arrayOf(carbonLayer, vignetteLayer))
    }

    private fun createGlassHudPanel(fillHex: String, borderHex: String, radius: Float): GradientDrawable {
        return GradientDrawable(
            GradientDrawable.Orientation.TOP_BOTTOM,
            intArrayOf(Color.parseColor("#1A2230"), Color.parseColor(fillHex))
        ).apply {
            setStroke(3, Color.parseColor(borderHex))
            cornerRadius = radius
        }
    }

    private fun createMetallicButtonDrawable(
        topHex: String,
        bottomHex: String,
        strokeHex: String,
        radius: Float
    ): GradientDrawable {
        return GradientDrawable(
            GradientDrawable.Orientation.TOP_BOTTOM,
            intArrayOf(Color.parseColor(topHex), Color.parseColor(bottomHex))
        ).apply {
            setStroke(3, Color.parseColor(strokeHex))
            cornerRadius = radius
        }
    }

    // ==========================================
    // CHAMFERED METALLIC COCKPIT FRAME OVERLAY
    // ==========================================
    private class CockpitFrameView(context: Context) : View(context) {
        private val bezelFillPaint = Paint(Paint.ANTI_ALIAS_FLAG)
        private val bezelStrokePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 3f
            color = Color.parseColor("#334459")
        }
        private val cyanAccentPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 2.5f
            color = Color.parseColor("#00E5FF")
        }
        private val greenAccentPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 2.5f
            color = Color.parseColor("#00FF88")
        }

        override fun onDraw(canvas: Canvas) {
            val w = width.toFloat()
            val h = height.toFloat()
            if (w <= 0f || h <= 0f) return

            val topY = h * 0.14f
            val bottomY = h * 0.56f
            val leftX = w * 0.24f
            val rightX = w * 0.76f
            val cham = 22f

            val centerHousing = Path().apply {
                moveTo(leftX + cham, topY)
                lineTo(rightX - cham, topY)
                lineTo(rightX, topY + cham)
                lineTo(rightX, bottomY - cham)
                lineTo(rightX - cham, bottomY)
                lineTo(leftX + cham, bottomY)
                lineTo(leftX, bottomY - cham)
                lineTo(leftX, topY + cham)
                close()
            }

            bezelFillPaint.shader = RadialGradient(
                w / 2f,
                (topY + bottomY) / 2f,
                w * 0.30f,
                intArrayOf(Color.parseColor("#131C26"), Color.parseColor("#0B1017")),
                null,
                Shader.TileMode.CLAMP
            )
            canvas.drawPath(centerHousing, bezelFillPaint)
            canvas.drawPath(centerHousing, bezelStrokePaint)

            val leftWing = Path().apply {
                moveTo(14f, bottomY - 16f)
                lineTo(leftX - 14f, bottomY - 16f)
                lineTo(leftX + 8f, bottomY + 8f)
            }
            val rightWing = Path().apply {
                moveTo(w - 14f, bottomY - 16f)
                lineTo(rightX + 14f, bottomY - 16f)
                lineTo(rightX - 8f, bottomY + 8f)
            }
            canvas.drawPath(leftWing, cyanAccentPaint)
            canvas.drawPath(rightWing, greenAccentPaint)
        }
    }

    private class GlowingLedView(context: Context) : View(context) {
        private var connected = false
        private val glowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            maskFilter = BlurMaskFilter(10f, BlurMaskFilter.Blur.NORMAL)
        }
        private val corePaint = Paint(Paint.ANTI_ALIAS_FLAG)
        private val highlightPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.argb(190, 255, 255, 255)
        }

        init {
            setLayerType(LAYER_TYPE_SOFTWARE, null)
        }

        fun setConnectedState(isConn: Boolean) {
            connected = isConn
            invalidate()
        }

        override fun onDraw(canvas: Canvas) {
            val cx = width / 2f
            val cy = height / 2f
            val color = if (connected) Color.parseColor("#00FF88") else Color.parseColor("#FF2A3C")
            glowPaint.color = color
            corePaint.color = color

            canvas.drawCircle(cx, cy, 10f, glowPaint)
            canvas.drawCircle(cx, cy, 6.5f, corePaint)
            canvas.drawCircle(cx - 2f, cy - 2f, 2f, highlightPaint)
        }
    }

    private class SignalBarsView(context: Context) : View(context) {
        private var activeBars = 0
        private val activePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#00FF88")
        }
        private val inactivePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#2A3444")
        }

        fun setSignalBars(bars: Int) {
            activeBars = bars.coerceIn(0, 4)
            invalidate()
        }

        override fun onDraw(canvas: Canvas) {
            val barWidth = width / 6f
            val gap = barWidth * 0.45f
            for (i in 1..4) {
                val left = (i - 1) * (barWidth + gap)
                val barHeight = height * (0.3f + i * 0.175f)
                val top = height - barHeight
                val rect = RectF(left, top, left + barWidth, height.toFloat())
                canvas.drawRoundRect(rect, 2f, 2f, if (i <= activeBars) activePaint else inactivePaint)
            }
        }
    }

    // ==========================================
    // RADIAL STEERING TELEMETRY GAUGE
    // ==========================================
    private class SteeringTelemetryGauge(context: Context) : View(context) {
        private var steer = 0.0f
        private var txLine = "TX // 0,0.0,0"
        private var txColor = Color.parseColor("#E6F4FF")

        private val outerRingPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 2f
            color = Color.parseColor("#334459")
        }
        private val trackPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 18f
            strokeCap = Paint.Cap.BUTT
            color = Color.parseColor("#18222F")
        }
        private val glowArcPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 24f
            strokeCap = Paint.Cap.BUTT
            maskFilter = BlurMaskFilter(14f, BlurMaskFilter.Blur.NORMAL)
        }
        private val activeArcPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 16f
            strokeCap = Paint.Cap.BUTT
        }
        private val needleGlowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            strokeWidth = 7f
            strokeCap = Paint.Cap.ROUND
            maskFilter = BlurMaskFilter(8f, BlurMaskFilter.Blur.NORMAL)
        }
        private val needleCorePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#E0F7FA")
            strokeWidth = 3.5f
            strokeCap = Paint.Cap.ROUND
        }
        private val pipHaloPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 3f
            maskFilter = BlurMaskFilter(10f, BlurMaskFilter.Blur.NORMAL)
        }
        private val pipRingPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 3f
        }
        private val pipCorePaint = Paint(Paint.ANTI_ALIAS_FLAG)
        private val majorTickPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#78909C")
            strokeWidth = 2f
        }
        private val minorTickPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#455A64")
            strokeWidth = 1.5f
        }
        private val hubFillPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#1F2836")
        }
        private val hubBorderPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 3f
            color = Color.parseColor("#4F627A")
        }
        private val scaleLabelPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#B0BEC5")
            textSize = 13f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.MONOSPACE
        }
        private val txTextPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            textSize = 21f
            letterSpacing = 0.08f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.create(Typeface.MONOSPACE, Typeface.BOLD)
        }
        private val steerReadoutPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            textSize = 15f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.create(Typeface.MONOSPACE, Typeface.BOLD)
        }

        init {
            setLayerType(LAYER_TYPE_SOFTWARE, null)
        }

        fun updateSteering(value: Float) {
            steer = value.coerceIn(-10f, 10f)
            invalidate()
        }

        fun updateTxReadout(text: String, color: Int) {
            txLine = text
            txColor = color
            invalidate()
        }

        override fun onDraw(canvas: Canvas) {
            val w = width.toFloat()
            val h = height.toFloat()
            if (w <= 0f || h <= 0f) return

            val cx = w / 2f
            val radius = min(w * 0.19f, h * 0.56f).coerceAtLeast(52f)
            val cy = h * 0.64f
            val arcBounds = RectF(cx - radius, cy - radius, cx + radius, cy + radius)

            val startAngle = 195f
            val totalSweep = 150f

            val outerR = radius + 13f
            canvas.drawArc(
                RectF(cx - outerR, cy - outerR, cx + outerR, cy + outerR),
                startAngle,
                totalSweep,
                false,
                outerRingPaint
            )

            canvas.drawArc(arcBounds, startAngle, totalSweep, false, trackPaint)

            val sweepAngle = (steer / 10f) * (totalSweep / 2f)
            val arcColor = when {
                abs(steer) < 0.2f -> Color.parseColor("#00E5FF")
                steer < 0 -> Color.parseColor("#FFAB00")
                else -> Color.parseColor("#00FF88")
            }
            glowArcPaint.color = arcColor
            activeArcPaint.color = arcColor
            needleGlowPaint.color = arcColor
            pipHaloPaint.color = arcColor
            pipRingPaint.color = arcColor
            pipCorePaint.color = arcColor

            if (abs(sweepAngle) > 0.5f) {
                canvas.drawArc(arcBounds, 270f, sweepAngle, false, glowArcPaint)
                canvas.drawArc(arcBounds, 270f, sweepAngle, false, activeArcPaint)
            }

            for (i in -30..30) {
                val angleDeg = 270.0 + (i / 30.0) * (totalSweep / 2.0)
                val rad = Math.toRadians(angleDeg)
                val isMajor = i % 5 == 0
                val r1 = radius - 13f
                val r2 = radius - (if (isMajor) 23f else 19f)
                val r3 = radius - 27f
                val r4 = radius - (if (isMajor) 35f else 31f)
                val p = if (isMajor) majorTickPaint else minorTickPaint

                canvas.drawLine(
                    (cx + r1 * cos(rad)).toFloat(),
                    (cy + r1 * sin(rad)).toFloat(),
                    (cx + r2 * cos(rad)).toFloat(),
                    (cy + r2 * sin(rad)).toFloat(),
                    p
                )
                canvas.drawLine(
                    (cx + r3 * cos(rad)).toFloat(),
                    (cy + r3 * sin(rad)).toFloat(),
                    (cx + r4 * cos(rad)).toFloat(),
                    (cy + r4 * sin(rad)).toFloat(),
                    p
                )
            }

            val labelItems = listOf(
                -10 to "L 10",
                -5 to "5",
                0 to "0",
                5 to "5",
                10 to "10 R"
            )
            for ((step, lbl) in labelItems) {
                val deg = 270.0 + (step / 10.0) * (totalSweep / 2.0)
                val rad = Math.toRadians(deg)
                val lr = radius + 28f
                canvas.drawText(
                    lbl,
                    (cx + lr * cos(rad)).toFloat(),
                    (cy + lr * sin(rad)).toFloat() + 5f,
                    scaleLabelPaint
                )
            }

            val needleAngleDeg = 270.0 + sweepAngle
            val needleRad = Math.toRadians(needleAngleDeg)
            val pipX = (cx + radius * cos(needleRad)).toFloat()
            val pipY = (cy + radius * sin(needleRad)).toFloat()

            canvas.drawLine(cx, cy, pipX, pipY, needleGlowPaint)
            canvas.drawLine(cx, cy, pipX, pipY, needleCorePaint)

            canvas.drawCircle(cx, cy, 13f, hubFillPaint)
            canvas.drawCircle(cx, cy, 13f, hubBorderPaint)

            canvas.drawCircle(pipX, pipY, 14f, pipHaloPaint)
            canvas.drawCircle(pipX, pipY, 12f, pipRingPaint)
            canvas.drawCircle(pipX, pipY, 7f, pipCorePaint)

            txTextPaint.color = txColor
            canvas.drawText(txLine, cx, cy + 36f, txTextPaint)

            val dirStr = when {
                steer < -0.2f -> String.format(Locale.US, "L %.1f", abs(steer))
                steer > 0.2f -> String.format(Locale.US, "R %.1f", steer)
                else -> "CENTER"
            }
            steerReadoutPaint.color = arcColor
            canvas.drawText(dirStr, cx + radius + 34f, cy + 28f, steerReadoutPaint)
        }
    }

    // ==========================================
    // DR. DRIVING / GT STEERING WHEEL WITH CASTER RETURN
    // ==========================================
    private class TouchSteeringPadView(context: Context) : View(context) {
        var onSteerChanged: ((Float, Float) -> Unit)? = null
        var maxLockDeg: Float = 95f

        private var visualSteer = 0f
        private var wheelAngleDeg = 0f
        private var lastTouchAngleDeg = 0f
        private var isTouching = false

        private val springHandler = Handler(Looper.getMainLooper())
        private val springReturnRunnable = object : Runnable {
            override fun run() {
                if (!isTouching && abs(wheelAngleDeg) > 0.2f) {
                    wheelAngleDeg *= 0.72f
                    if (abs(wheelAngleDeg) < 1.0f) {
                        wheelAngleDeg = 0f
                    }
                    emitSteeringFromAngle()
                    invalidate()
                    if (wheelAngleDeg != 0f) {
                        springHandler.postDelayed(this, 16L)
                    }
                }
            }
        }

        private val deckBgPaint = Paint(Paint.ANTI_ALIAS_FLAG)
        private val deckStrokePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 2.5f
            color = Color.parseColor("#243242")
        }
        private val rimShadowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 38f
            color = Color.argb(180, 0, 0, 0)
            maskFilter = BlurMaskFilter(14f, BlurMaskFilter.Blur.NORMAL)
        }
        private val rimGlowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 36f
            maskFilter = BlurMaskFilter(20f, BlurMaskFilter.Blur.NORMAL)
        }
        private val tireRimPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 32f
            color = Color.parseColor("#18202C")
        }
        private val rimOuterBevelPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 2.5f
            color = Color.parseColor("#5C7684")
        }
        private val rimInnerBevelPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 2f
            color = Color.parseColor("#2E3B4E")
        }
        private val gripBolsterPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 35f
            strokeCap = Paint.Cap.ROUND
            color = Color.parseColor("#273447")
        }
        private val topMarkerPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 34f
            color = Color.parseColor("#FF1E27")
        }
        private val spokeMetalPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#2A3547")
            strokeWidth = 28f
            strokeCap = Paint.Cap.BUTT
        }
        private val spokeHighlightPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#00E5FF")
            strokeWidth = 3.5f
        }
        private val hubFillPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#101620")
        }
        private val hubRingPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 4f
        }
        private val hubBrandPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE
            textSize = 20f
            letterSpacing = 0.1f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.create(Typeface.DEFAULT_BOLD, Typeface.ITALIC)
        }
        private val hubValuePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            textSize = 16f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.create(Typeface.MONOSPACE, Typeface.BOLD)
        }

        init {
            setLayerType(LAYER_TYPE_SOFTWARE, null)
        }

        fun resetCenter() {
            springHandler.removeCallbacks(springReturnRunnable)
            visualSteer = 0f
            wheelAngleDeg = 0f
            isTouching = false
            invalidate()
        }

        private fun computeTouchAngle(x: Float, y: Float): Float {
            val cx = width / 2f
            val cy = height / 2f
            return Math.toDegrees(atan2((y - cy).toDouble(), (x - cx).toDouble())).toFloat()
        }

        private fun normalizeDeltaAngle(delta: Float): Float {
            var d = delta
            while (d > 180f) d -= 360f
            while (d < -180f) d += 360f
            return d
        }

        private fun emitSteeringFromAngle() {
            val absAngle = abs(wheelAngleDeg)
            val calibratedVisual = if (absAngle <= WHEEL_DEADZONE_DEG) {
                0.0f
            } else {
                val effectiveMax = (maxLockDeg - WHEEL_DEADZONE_DEG).coerceAtLeast(10f)
                val ratio = ((absAngle - WHEEL_DEADZONE_DEG) / effectiveMax).coerceIn(0.0f, 1.0f)
                val curved = ratio.pow(WHEEL_EXPO)
                sign(wheelAngleDeg) * curved * 10.0f
            }

            val steppedVisual = (Math.round(calibratedVisual * 10f) / 10f)
            if (steppedVisual != visualSteer) {
                visualSteer = steppedVisual
                val physicalSteer = if (visualSteer == 0.0f) 0.0f else -visualSteer
                onSteerChanged?.invoke(physicalSteer, visualSteer)
            }
        }

        override fun performClick(): Boolean {
            return super.performClick()
        }

        override fun onTouchEvent(event: MotionEvent): Boolean {
            when (event.action) {
                MotionEvent.ACTION_DOWN -> {
                    springHandler.removeCallbacks(springReturnRunnable)
                    isTouching = true
                    lastTouchAngleDeg = computeTouchAngle(event.x, event.y)
                    invalidate()
                    return true
                }
                MotionEvent.ACTION_MOVE -> {
                    val currentTouchAngle = computeTouchAngle(event.x, event.y)
                    val delta = normalizeDeltaAngle(currentTouchAngle - lastTouchAngleDeg)
                    lastTouchAngleDeg = currentTouchAngle

                    wheelAngleDeg = (wheelAngleDeg + delta).coerceIn(-maxLockDeg, maxLockDeg)
                    emitSteeringFromAngle()
                    invalidate()
                    return true
                }
                MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                    isTouching = false
                    performClick()
                    springHandler.removeCallbacks(springReturnRunnable)
                    springHandler.post(springReturnRunnable)
                    invalidate()
                    return true
                }
            }
            return super.onTouchEvent(event)
        }

        override fun onDraw(canvas: Canvas) {
            val w = width.toFloat()
            val h = height.toFloat()
            if (w <= 0f || h <= 0f) return

            val cx = w / 2f
            val cy = h / 2f
            val radius = (min(w, h) / 2f - 22f).coerceAtLeast(48f)
            val rimBounds = RectF(cx - radius, cy - radius, cx + radius, cy + radius)

            deckBgPaint.shader = RadialGradient(
                cx, cy, radius + 20f,
                intArrayOf(Color.parseColor("#121A24"), Color.parseColor("#0A0E14")),
                null,
                Shader.TileMode.CLAMP
            )
            canvas.drawCircle(cx, cy, radius + 20f, deckBgPaint)
            canvas.drawCircle(cx, cy, radius + 20f, deckStrokePaint)

            val activeColor = when {
                abs(visualSteer) < 0.2f -> Color.parseColor("#00E5FF")
                visualSteer < 0 -> Color.parseColor("#FFAB00")
                else -> Color.parseColor("#00FF88")
            }

            canvas.save()
            canvas.rotate(wheelAngleDeg, cx, cy)

            canvas.drawCircle(cx, cy + 4f, radius, rimShadowPaint)
            if (isTouching) {
                rimGlowPaint.color = activeColor
                canvas.drawCircle(cx, cy, radius, rimGlowPaint)
            }

            canvas.drawCircle(cx, cy, radius, tireRimPaint)

            canvas.drawArc(rimBounds, 150f, 60f, false, gripBolsterPaint)
            canvas.drawArc(rimBounds, -30f, 60f, false, gripBolsterPaint)
            canvas.drawArc(rimBounds, 263f, 14f, false, topMarkerPaint)

            canvas.drawCircle(cx, cy, radius + 16f, rimOuterBevelPaint)
            canvas.drawCircle(cx, cy, radius - 16f, rimInnerBevelPaint)

            val hubR = radius * 0.34f
            val spokeAngles = floatArrayOf(180f, 0f, 90f)
            for (deg in spokeAngles) {
                val rad = Math.toRadians(deg.toDouble())
                val sx = (cx + hubR * cos(rad)).toFloat()
                val sy = (cy + hubR * sin(rad)).toFloat()
                val ex = (cx + (radius - 14f) * cos(rad)).toFloat()
                val ey = (cy + (radius - 14f) * sin(rad)).toFloat()
                canvas.drawLine(sx, sy, ex, ey, spokeMetalPaint)
                canvas.drawLine(sx, sy, ex, ey, spokeHighlightPaint)
            }

            canvas.drawCircle(cx, cy, hubR, hubFillPaint)
            hubRingPaint.color = activeColor
            canvas.drawCircle(cx, cy, hubR, hubRingPaint)

            canvas.restore()

            canvas.drawText("APEX", cx, cy - 2f, hubBrandPaint)
            hubValuePaint.color = activeColor
            val hubLabel = when {
                visualSteer < -0.2f -> String.format(Locale.US, "L %.1f", abs(visualSteer))
                visualSteer > 0.2f -> String.format(Locale.US, "R %.1f", visualSteer)
                else -> "0.0"
            }
            canvas.drawText(hubLabel, cx, cy + 18f, hubValuePaint)
        }
    }

    private enum class PedalType { BRAKE, ACCELERATOR }

    // ==========================================
    // SCULPTED AUTOMOTIVE PEDALS
    // ==========================================
    private class RacingPedalView(
        context: Context,
        private val pedalType: PedalType,
        private val mainLabel: String,
        private val subLabel: String,
        private val accentColor: Int
    ) : View(context) {

        var isPressedState: Boolean = false
            set(value) {
                field = value
                invalidate()
            }

        private val glowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            maskFilter = BlurMaskFilter(18f, BlurMaskFilter.Blur.NORMAL)
        }
        private val housingPaint = Paint(Paint.ANTI_ALIAS_FLAG)
        private val housingStrokePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 2.5f
        }
        private val pedalPadPaint = Paint(Paint.ANTI_ALIAS_FLAG)
        private val pedalBevelPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 2.5f
        }
        private val treadPaint = Paint(Paint.ANTI_ALIAS_FLAG)
        private val diamondPaint = Paint(Paint.ANTI_ALIAS_FLAG)
        private val titlePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            textSize = 18f
            letterSpacing = 0.06f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.DEFAULT_BOLD
        }
        private val subPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            textSize = 12f
            letterSpacing = 0.1f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.MONOSPACE
        }

        init {
            setLayerType(LAYER_TYPE_SOFTWARE, null)
        }

        override fun performClick(): Boolean {
            return super.performClick()
        }

        override fun onDraw(canvas: Canvas) {
            val w = width.toFloat()
            val h = height.toFloat()
            if (w <= 0f || h <= 0f) return

            val pad = 5f
            val pressOffset = if (isPressedState) 4f else 0f
            val housingRect = RectF(pad, pad, w - pad, h - pad)

            if (isPressedState) {
                glowPaint.color = accentColor
                canvas.drawRoundRect(housingRect, 18f, 18f, glowPaint)
            }

            housingPaint.shader = LinearGradient(
                0f, housingRect.top, 0f, housingRect.bottom,
                if (pedalType == PedalType.ACCELERATOR) Color.parseColor("#12261E") else Color.parseColor("#1D222C"),
                Color.parseColor("#0B0F15"),
                Shader.TileMode.CLAMP
            )
            canvas.drawRoundRect(housingRect, 18f, 18f, housingPaint)

            housingStrokePaint.color = if (isPressedState) Color.WHITE else accentColor
            canvas.drawRoundRect(housingRect, 18f, 18f, housingStrokePaint)

            val cx = w / 2f
            val padTop = housingRect.top + 14f + pressOffset
            val padBottom = housingRect.bottom - 42f + pressOffset

            if (pedalType == PedalType.BRAKE) {
                val topHalfW = (w * 0.29f).coerceAtLeast(28f)
                val botHalfW = (w * 0.24f).coerceAtLeast(24f)
                val brakePath = Path().apply {
                    moveTo(cx - topHalfW, padTop + 8f)
                    quadTo(cx, padTop - 3f, cx + topHalfW, padTop + 8f)
                    lineTo(cx + botHalfW, padBottom - 6f)
                    quadTo(cx, padBottom + 3f, cx - botHalfW, padBottom - 6f)
                    close()
                }

                pedalPadPaint.shader = LinearGradient(
                    0f, padTop, 0f, padBottom,
                    if (isPressedState) Color.parseColor("#FFAB00") else Color.parseColor("#4B5565"),
                    if (isPressedState) Color.parseColor("#D55B00") else Color.parseColor("#242A35"),
                    Shader.TileMode.CLAMP
                )
                canvas.drawPath(brakePath, pedalPadPaint)

                pedalBevelPaint.color = if (isPressedState) Color.WHITE else Color.parseColor("#78869C")
                canvas.drawPath(brakePath, pedalBevelPaint)

                treadPaint.color = if (isPressedState) Color.parseColor("#5C2600") else Color.parseColor("#181D26")
                val slots = 4
                val usableH = (padBottom - padTop) * 0.68f
                val stepY = usableH / slots
                for (i in 0 until slots) {
                    val sy = padTop + 14f + i * stepY
                    val halfSlotW = topHalfW * 0.68f
                    canvas.drawRoundRect(
                        RectF(cx - halfSlotW, sy, cx + halfSlotW, sy + 6f),
                        3f,
                        3f,
                        treadPaint
                    )
                }
            } else {
                val topHalfW = (w * 0.17f).coerceAtLeast(20f)
                val botHalfW = (w * 0.25f).coerceAtLeast(28f)
                val skew = w * 0.04f
                val accelPath = Path().apply {
                    moveTo(cx - topHalfW + skew, padTop)
                    lineTo(cx + topHalfW + skew, padTop)
                    lineTo(cx + botHalfW, padBottom)
                    lineTo(cx - botHalfW, padBottom)
                    close()
                }

                pedalPadPaint.shader = LinearGradient(
                    0f, padTop, 0f, padBottom,
                    if (isPressedState) Color.parseColor("#00FF88") else Color.parseColor("#1E3D31"),
                    if (isPressedState) Color.parseColor("#00A854") else Color.parseColor("#11261E"),
                    Shader.TileMode.CLAMP
                )
                canvas.drawPath(accelPath, pedalPadPaint)

                pedalBevelPaint.color = if (isPressedState) Color.WHITE else Color.parseColor("#00E676")
                canvas.drawPath(accelPath, pedalBevelPaint)

                val starCy = padBottom - 20f
                val rOuter = 11f
                val rInner = 4f
                val starPath = Path().apply {
                    moveTo(cx, starCy - rOuter)
                    lineTo(cx + rInner, starCy - rInner)
                    lineTo(cx + rOuter, starCy)
                    lineTo(cx + rInner, starCy + rInner)
                    lineTo(cx, starCy + rOuter)
                    lineTo(cx - rInner, starCy + rInner)
                    lineTo(cx - rOuter, starCy)
                    lineTo(cx - rInner, starCy - rInner)
                    close()
                }
                diamondPaint.color = if (isPressedState) Color.parseColor("#062415") else Color.parseColor("#4D7A67")
                canvas.drawPath(starPath, diamondPaint)
            }

            titlePaint.color = if (isPressedState) Color.WHITE else Color.parseColor("#E0E8F0")
            subPaint.color = accentColor

            canvas.drawText(mainLabel, cx, housingRect.bottom - 21f, titlePaint)
            canvas.drawText(subLabel, cx, housingRect.bottom - 8f, subPaint)
        }
    }

    // ==========================================
    // COMPACT TOP-HUD EMERGENCY KILL SWITCH
    // ==========================================
    private class EmergencyStopView(context: Context) : View(context) {
        private var isFlashing = false
        private val glowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#FF1744")
            maskFilter = BlurMaskFilter(12f, BlurMaskFilter.Blur.NORMAL)
        }
        private val bodyPaint = Paint(Paint.ANTI_ALIAS_FLAG)
        private val ringPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 3f
            color = Color.parseColor("#FF8A80")
        }
        private val textPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE
            textSize = 15f
            letterSpacing = 0.06f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.DEFAULT_BOLD
        }
        private val subPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#FFCDD2")
            textSize = 9.5f
            letterSpacing = 0.08f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.MONOSPACE
        }

        init {
            setLayerType(LAYER_TYPE_SOFTWARE, null)
        }

        fun pulseTrigger() {
            isFlashing = true
            invalidate()
            postDelayed({
                isFlashing = false
                invalidate()
            }, 400)
        }

        override fun onDraw(canvas: Canvas) {
            val pad = 3f
            val rect = RectF(pad, pad, width - pad, height - pad)

            glowPaint.alpha = if (isFlashing) 255 else 140
            canvas.drawRoundRect(rect, 12f, 12f, glowPaint)

            bodyPaint.shader = LinearGradient(
                0f, rect.top, 0f, rect.bottom,
                if (isFlashing) Color.parseColor("#FF5252") else Color.parseColor("#E51C24"),
                Color.parseColor("#8A080E"),
                Shader.TileMode.CLAMP
            )
            canvas.drawRoundRect(rect, 12f, 12f, bodyPaint)
            canvas.drawRoundRect(rect, 12f, 12f, ringPaint)

            canvas.drawText("E-STOP", width / 2f, rect.centerY() + 1f, textPaint)
            canvas.drawText("KILL 0,0,0", width / 2f, rect.bottom - 6f, subPaint)
        }
    }
}
