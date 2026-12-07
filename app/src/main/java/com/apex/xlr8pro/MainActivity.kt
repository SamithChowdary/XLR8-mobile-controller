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
    }

    @Volatile private var throttleState = 0
    @Volatile private var steeringValue = 0.0f
    @Volatile private var isConnected = false
    @Volatile private var isEmergencyStopped = false
    @Volatile private var isTouchMode = false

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
    private lateinit var telemetryText: TextView
    private lateinit var steeringGauge: SteeringTelemetryGauge
    private lateinit var modeBtn: Button
    private lateinit var connectBtn: Button
    private lateinit var disconnectBtn: Button

    // Mode 1 (Tilt) views
    private lateinit var tiltControlsContainer: LinearLayout
    private lateinit var estopBtn: EmergencyStopView
    private lateinit var reverseBtn: RacingPedalView
    private lateinit var accelBtn: RacingPedalView

    // Mode 2 (Touch Left Pedals: Brake Left, Accel Right + Right Steering Wheel) views
    private lateinit var touchControlsContainer: LinearLayout
    private lateinit var touchEstopBtn: EmergencyStopView
    private lateinit var touchReverseBtn: RacingPedalView
    private lateinit var touchAccelBtn: RacingPedalView
    private lateinit var touchSteerPad: TouchSteeringPadView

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
                val gy = if (abs(steeringValue) < 0.35f) 0f else steeringValue
                val packetStr = String.format(Locale.US, "%d,%.1f,0", gx, gy)
                sendUdpPacket(packetStr)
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

        val mainLayout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(36, 20, 36, 22)
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
        }

        val topBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            background = createGlassHudPanel("#141923", "#2E3A4E", 18f)
            setPadding(28, 14, 28, 14)
            elevation = 12f
        }

        val titleCol = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1.15f)
        }
        val brandRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }
        val accentStripe = View(this).apply {
            layoutParams = LinearLayout.LayoutParams(10, 44).apply { rightMargin = 14 }
            background = GradientDrawable(
                GradientDrawable.Orientation.TOP_BOTTOM,
                intArrayOf(Color.parseColor("#FF1E27"), Color.parseColor("#00E5FF"))
            ).apply { cornerRadius = 5f }
        }
        val titleStack = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
        }
        val titleText = TextView(this).apply {
            text = "APEX"
            setTextColor(Color.WHITE)
            textSize = 22f
            letterSpacing = 0.12f
            typeface = Typeface.create(Typeface.DEFAULT_BOLD, Typeface.ITALIC)
        }
        ssidText = TextView(this).apply {
            text = "UDP LINK // $TARGET_IP:$TARGET_PORT ($TARGET_SSID)"
            setTextColor(Color.parseColor("#00E5FF"))
            textSize = 10.5f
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
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1.25f)
        }
        val statusRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER
        }
        statusLedView = GlowingLedView(this).apply {
            layoutParams = LinearLayout.LayoutParams(42, 42).apply { rightMargin = 8 }
        }
        statusText = TextView(this).apply {
            text = "DISCONNECTED"
            setTextColor(Color.parseColor("#FF2A3C"))
            textSize = 15f
            letterSpacing = 0.06f
            typeface = Typeface.DEFAULT_BOLD
        }
        signalBarsView = SignalBarsView(this).apply {
            layoutParams = LinearLayout.LayoutParams(54, 34).apply { leftMargin = 14 }
        }
        statusRow.addView(statusLedView)
        statusRow.addView(statusText)
        statusRow.addView(signalBarsView)

        qualityText = TextView(this).apply {
            text = "SIGNAL: -- | SSID: CHECKING..."
            setTextColor(Color.parseColor("#90A4AE"))
            textSize = 10.5f
            typeface = Typeface.MONOSPACE
        }
        statusCol.addView(statusRow)
        statusCol.addView(qualityText)

        val btnCol = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.END
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1.55f)
        }
        modeBtn = Button(this).apply {
            text = "MODE: TILT"
            setTextColor(Color.parseColor("#00E5FF"))
            textSize = 12f
            letterSpacing = 0.05f
            typeface = Typeface.DEFAULT_BOLD
            background = createMetallicButtonDrawable("#1A2636", "#101822", "#00E5FF", 14f)
            setPadding(22, 10, 22, 10)
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { rightMargin = 12 }
            setOnClickListener { toggleControlMode() }
        }
        connectBtn = Button(this).apply {
            text = "CONNECT"
            setTextColor(Color.parseColor("#05140B"))
            textSize = 12.5f
            letterSpacing = 0.05f
            typeface = Typeface.DEFAULT_BOLD
            background = createMetallicButtonDrawable("#00FF88", "#00B85C", "#80FFCC", 14f)
            setPadding(24, 10, 24, 10)
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { rightMargin = 12 }
            setOnClickListener { connectToApexWifi() }
        }
        disconnectBtn = Button(this).apply {
            text = "DISCONNECT"
            setTextColor(Color.parseColor("#E0E6ED"))
            textSize = 12.5f
            letterSpacing = 0.05f
            typeface = Typeface.DEFAULT_BOLD
            background = createMetallicButtonDrawable("#2B3445", "#19202B", "#4F5E7A", 14f)
            setPadding(20, 10, 20, 10)
            setOnClickListener { disconnectFromCar() }
        }
        btnCol.addView(modeBtn)
        btnCol.addView(connectBtn)
        btnCol.addView(disconnectBtn)

        topBar.addView(titleCol)
        topBar.addView(statusCol)
        topBar.addView(btnCol)
        mainLayout.addView(topBar)

        val centerHud = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                0,
                1f
            )
        }

        steeringGauge = SteeringTelemetryGauge(this).apply {
            layoutParams = LinearLayout.LayoutParams(780, 175)
        }

        telemetryText = TextView(this).apply {
            text = "TX // 0,0.0,0"
            setTextColor(Color.WHITE)
            textSize = 20f
            letterSpacing = 0.1f
            typeface = Typeface.MONOSPACE
            gravity = Gravity.CENTER
            background = createGlassHudPanel("#0E131B", "#263447", 14f)
            setPadding(42, 10, 42, 10)
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { topMargin = 8 }
        }

        centerHud.addView(steeringGauge)
        centerHud.addView(telemetryText)
        mainLayout.addView(centerHud)

        // ==========================================
        // MODE 1: TILT STEERING + SPLIT PEDALS
        // ==========================================
        tiltControlsContainer = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.BOTTOM
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            )
        }

        reverseBtn = RacingPedalView(
            context = this,
            mainLabel = "REVERSE / BRAKE",
            subLabel = "GX -10",
            idleTopColor = Color.parseColor("#252C3A"),
            idleBottomColor = Color.parseColor("#131720"),
            activeTopColor = Color.parseColor("#FFAB00"),
            activeBottomColor = Color.parseColor("#D55B00"),
            accentColor = Color.parseColor("#FF9100")
        ).apply {
            layoutParams = LinearLayout.LayoutParams(0, 255, 1.25f)
            setOnTouchListener { _, event -> handlePedalTouch(event, -10, this) }
        }

        estopBtn = EmergencyStopView(this).apply {
            layoutParams = LinearLayout.LayoutParams(0, 225, 0.95f).apply {
                leftMargin = 28
                rightMargin = 28
            }
            setOnClickListener { triggerEmergencyStop() }
        }

        accelBtn = RacingPedalView(
            context = this,
            mainLabel = "ACCELERATOR",
            subLabel = "GX +10",
            idleTopColor = Color.parseColor("#1A2B24"),
            idleBottomColor = Color.parseColor("#0F1A15"),
            activeTopColor = Color.parseColor("#00FF88"),
            activeBottomColor = Color.parseColor("#00A854"),
            accentColor = Color.parseColor("#00E676")
        ).apply {
            layoutParams = LinearLayout.LayoutParams(0, 255, 1.25f)
            setOnTouchListener { _, event -> handlePedalTouch(event, 10, this) }
        }

        tiltControlsContainer.addView(reverseBtn)
        tiltControlsContainer.addView(estopBtn)
        tiltControlsContainer.addView(accelBtn)
        mainLayout.addView(tiltControlsContainer)

        // ==========================================
        // MODE 2: LEFT PEDALS (BRAKE LEFT, ACCEL RIGHT) + RIGHT DR. DRIVING WHEEL
        // ==========================================
        touchControlsContainer = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.BOTTOM
            visibility = View.GONE
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            )
        }

        val leftPedalGroup = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.BOTTOM
            layoutParams = LinearLayout.LayoutParams(0, 275, 1.45f)
        }

        touchReverseBtn = RacingPedalView(
            context = this,
            mainLabel = "BRAKE / REV",
            subLabel = "GX -10",
            idleTopColor = Color.parseColor("#252C3A"),
            idleBottomColor = Color.parseColor("#131720"),
            activeTopColor = Color.parseColor("#FFAB00"),
            activeBottomColor = Color.parseColor("#D55B00"),
            accentColor = Color.parseColor("#FF9100")
        ).apply {
            layoutParams = LinearLayout.LayoutParams(0, 235, 1f)
            setOnTouchListener { _, event -> handlePedalTouch(event, -10, this) }
        }

        touchAccelBtn = RacingPedalView(
            context = this,
            mainLabel = "ACCEL",
            subLabel = "GX +10",
            idleTopColor = Color.parseColor("#1A2B24"),
            idleBottomColor = Color.parseColor("#0F1A15"),
            activeTopColor = Color.parseColor("#00FF88"),
            activeBottomColor = Color.parseColor("#00A854"),
            accentColor = Color.parseColor("#00E676")
        ).apply {
            layoutParams = LinearLayout.LayoutParams(0, 275, 1f)
            setOnTouchListener { _, event -> handlePedalTouch(event, 10, this) }
        }

        // Brake on left, Accelerator to its right
        leftPedalGroup.addView(touchReverseBtn)
        leftPedalGroup.addView(touchAccelBtn)

        touchEstopBtn = EmergencyStopView(this).apply {
            layoutParams = LinearLayout.LayoutParams(0, 215, 0.75f).apply {
                leftMargin = 16
                rightMargin = 16
            }
            setOnClickListener { triggerEmergencyStop() }
        }

        touchSteerPad = TouchSteeringPadView(this).apply {
            layoutParams = LinearLayout.LayoutParams(0, 310, 1.3f)
            onSteerChanged = { newSteer ->
                if (isTouchMode) {
                    steeringValue = newSteer
                    val displaySteer = if (abs(steeringValue) < 0.35f) 0f else steeringValue
                    steeringGauge.updateSteering(displaySteer)
                }
            }
        }

        touchControlsContainer.addView(leftPedalGroup)
        touchControlsContainer.addView(touchEstopBtn)
        touchControlsContainer.addView(touchSteerPad)
        mainLayout.addView(touchControlsContainer)

        root.addView(mainLayout)
        setContentView(root)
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
                val gy = if (abs(steeringValue) < 0.35f) 0f else steeringValue
                sendUdpPacket(String.format(Locale.US, "0,%.1f,0", gy))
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
        sendUdpPacket("0,0.0,0")
        vibratePulse(40)

        if (isTouchMode) {
            modeBtn.text = "MODE: TOUCH"
            modeBtn.setTextColor(Color.parseColor("#00FF88"))
            modeBtn.background = createMetallicButtonDrawable("#142B22", "#0B1A14", "#00FF88", 14f)
            tiltControlsContainer.visibility = View.GONE
            touchControlsContainer.visibility = View.VISIBLE
        } else {
            modeBtn.text = "MODE: TILT"
            modeBtn.setTextColor(Color.parseColor("#00E5FF"))
            modeBtn.background = createMetallicButtonDrawable("#1A2636", "#101822", "#00E5FF", 14f)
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
            qualityText.text = "REQUESTING WIFI: $TARGET_SSID"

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
        touchEstopBtn.pulseTrigger()
        vibratePulse(180)
        telemetryText.text = "EMERGENCY STOP // 0,0,0 (x20)"
        telemetryText.setTextColor(Color.parseColor("#FF5252"))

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
            telemetryText.text = "SAFE STOP ($reason) // 0,0,0"
        }
    }

    private fun sendUdpPacket(payload: String) {
        netExecutor.execute {
            sendUdpPacketSync(payload)
        }
    }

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

        val lateralG = if (rotation == Surface.ROTATION_270) y else -y
        val norm = sqrt(x * x + y * y + z * z).coerceAtLeast(0.1f)
        val tiltAngleDeg = Math.toDegrees(atan2(lateralG.toDouble(), norm.toDouble())).toFloat()

        val maxTiltDeg = 35.0f
        val rawSteer = ((tiltAngleDeg / maxTiltDeg) * 10.0f).coerceIn(-10.0f, 10.0f)

        filteredSteering = filteredSteering + 0.35f * (rawSteer - filteredSteering)
        steeringValue = (Math.round(filteredSteering * 10f) / 10f)

        val displaySteer = if (abs(steeringValue) < 0.35f) 0f else steeringValue
        steeringGauge.updateSteering(displaySteer)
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
            rssi >= -55 -> 4 to "EXCELLENT ($rssi dBm)"
            rssi >= -67 -> 3 to "GOOD ($rssi dBm)"
            rssi >= -78 -> 2 to "FAIR ($rssi dBm)"
            rssi > -120 -> 1 to "WEAK ($rssi dBm)"
            else -> 0 to "NO LINK"
        }
        signalBarsView.setSignalBars(bars)
        qualityText.text = "SIGNAL: $qualityLabel | SSID: $ssid"
    }

    private fun getCurrentWifiSsid(): String {
        val wifiManager = applicationContext.getSystemService(Context.WIFI_SERVICE) as WifiManager
        @Suppress("DEPRECATION")
        val rawSsid = wifiManager.connectionInfo?.ssid ?: return "UNKNOWN"
        return rawSsid.removePrefix("\"").removeSuffix("\"")
    }

    private fun updateTelemetryUI(packet: String) {
        telemetryText.setTextColor(
            when {
                throttleState > 0 -> Color.parseColor("#00FF88")
                throttleState < 0 -> Color.parseColor("#FFAB00")
                else -> Color.parseColor("#E0F7FA")
            }
        )
        telemetryText.text = "TX // $packet"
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
        val tile = 28
        val bitmap = Bitmap.createBitmap(tile, tile, Bitmap.Config.ARGB_8888)
        val canvas = Canvas(bitmap)

        val basePaint = Paint().apply { color = Color.parseColor("#0A0D12") }
        val lightFiber = Paint().apply { color = Color.parseColor("#1B212C") }
        val midFiber = Paint().apply { color = Color.parseColor("#131820") }
        val highlightEdge = Paint().apply {
            color = Color.parseColor("#252E3D")
            strokeWidth = 1.5f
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
                Color.parseColor("#3300E5FF"),
                Color.parseColor("#110A0D12"),
                Color.parseColor("#CC05070A")
            )
        )

        return LayerDrawable(arrayOf(carbonLayer, vignetteLayer))
    }

    private fun createGlassHudPanel(fillHex: String, borderHex: String, radius: Float): GradientDrawable {
        return GradientDrawable(
            GradientDrawable.Orientation.TOP_BOTTOM,
            intArrayOf(Color.parseColor("#1C2331"), Color.parseColor(fillHex))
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

    private class GlowingLedView(context: Context) : View(context) {
        private var connected = false
        private val glowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            maskFilter = BlurMaskFilter(14f, BlurMaskFilter.Blur.NORMAL)
        }
        private val corePaint = Paint(Paint.ANTI_ALIAS_FLAG)
        private val highlightPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.argb(180, 255, 255, 255)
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

            canvas.drawCircle(cx, cy, 15f, glowPaint)
            canvas.drawCircle(cx, cy, 10f, corePaint)
            canvas.drawCircle(cx - 3f, cy - 3f, 3f, highlightPaint)
        }
    }

    private class SignalBarsView(context: Context) : View(context) {
        private var activeBars = 0
        private val activePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#00E5FF")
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
                canvas.drawRoundRect(rect, 3f, 3f, if (i <= activeBars) activePaint else inactivePaint)
            }
        }
    }

    private class SteeringTelemetryGauge(context: Context) : View(context) {
        private var steer = 0.0f

        private val trackPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 22f
            strokeCap = Paint.Cap.ROUND
            color = Color.parseColor("#1D2533")
        }
        private val glowArcPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 28f
            strokeCap = Paint.Cap.ROUND
            maskFilter = BlurMaskFilter(16f, BlurMaskFilter.Blur.NORMAL)
        }
        private val activeArcPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 18f
            strokeCap = Paint.Cap.ROUND
        }
        private val needleLinePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE
            strokeWidth = 6f
            strokeCap = Paint.Cap.ROUND
        }
        private val pipGlowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            maskFilter = BlurMaskFilter(14f, BlurMaskFilter.Blur.NORMAL)
        }
        private val pipCorePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE
        }
        private val tickPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#607D8B")
            strokeWidth = 3f
        }
        private val zeroTickPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE
            strokeWidth = 5f
        }
        private val valueTextPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE
            textSize = 40f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.create(Typeface.MONOSPACE, Typeface.BOLD)
        }
        private val subLabelPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#00E5FF")
            textSize = 19f
            letterSpacing = 0.12f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.DEFAULT_BOLD
        }

        init {
            setLayerType(LAYER_TYPE_SOFTWARE, null)
        }

        fun updateSteering(value: Float) {
            steer = value.coerceIn(-10f, 10f)
            invalidate()
        }

        override fun onDraw(canvas: Canvas) {
            val cx = width / 2f
            val radius = width * 0.42f
            val cy = radius + 28f
            val arcBounds = RectF(cx - radius, cy - radius, cx + radius, cy + radius)

            val startAngle = 215f
            val totalSweep = 110f

            canvas.drawArc(arcBounds, startAngle, totalSweep, false, trackPaint)

            val sweepAngle = (steer / 10f) * (totalSweep / 2f)
            val arcColor = when {
                abs(steer) < 0.35f -> Color.parseColor("#00E5FF")
                steer < 0 -> Color.parseColor("#FFAB00")
                else -> Color.parseColor("#00FF88")
            }
            glowArcPaint.color = arcColor
            activeArcPaint.color = arcColor
            pipGlowPaint.color = arcColor

            if (abs(sweepAngle) > 0.5f) {
                canvas.drawArc(arcBounds, 270f, sweepAngle, false, glowArcPaint)
                canvas.drawArc(arcBounds, 270f, sweepAngle, false, activeArcPaint)
            }

            for (i in -10..10 step 2) {
                val angleDeg = 270.0 + (i / 10.0) * (totalSweep / 2.0)
                val rad = Math.toRadians(angleDeg)
                val innerR = radius - 22f
                val outerR = radius + 22f
                val p = if (i == 0) zeroTickPaint else tickPaint
                canvas.drawLine(
                    (cx + innerR * cos(rad)).toFloat(),
                    (cy + innerR * sin(rad)).toFloat(),
                    (cx + outerR * cos(rad)).toFloat(),
                    (cy + outerR * sin(rad)).toFloat(),
                    p
                )
            }

            val needleAngleDeg = 270.0 + sweepAngle
            val needleRad = Math.toRadians(needleAngleDeg)
            val pipX = (cx + radius * cos(needleRad)).toFloat()
            val pipY = (cy + radius * sin(needleRad)).toFloat()
            val needleInnerX = (cx + (radius - 26f) * cos(needleRad)).toFloat()
            val needleInnerY = (cy + (radius - 26f) * sin(needleRad)).toFloat()
            val needleOuterX = (cx + (radius + 26f) * cos(needleRad)).toFloat()
            val needleOuterY = (cy + (radius + 26f) * sin(needleRad)).toFloat()

            canvas.drawLine(needleInnerX, needleInnerY, needleOuterX, needleOuterY, needleLinePaint)
            canvas.drawCircle(pipX, pipY, 15f, pipGlowPaint)
            canvas.drawCircle(pipX, pipY, 8.5f, pipCorePaint)

            val dirLabel = when {
                steer < -0.35f -> "LEFT"
                steer > 0.35f -> "RIGHT"
                else -> "CENTER"
            }
            canvas.drawText(
                String.format(Locale.US, "GY %+.1f  [%s]", steer, dirLabel),
                cx,
                height - 46f,
                valueTextPaint
            )
            canvas.drawText("STEERING TELEMETRY", cx, height - 14f, subLabelPaint)
        }
    }

    // ==========================================
    // DR. DRIVING STYLE ROTARY STEERING WHEEL
    // ==========================================
    private class TouchSteeringPadView(context: Context) : View(context) {
        var onSteerChanged: ((Float) -> Unit)? = null
        private var currentSteer = 0f
        private var wheelAngleDeg = 0f
        private var lastTouchAngleDeg = 0f
        private var isTouching = false

        companion object {
            private const val MAX_LOCK_DEG = 135f
        }

        private val rimGlowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 34f
            maskFilter = BlurMaskFilter(18f, BlurMaskFilter.Blur.NORMAL)
        }
        private val tireRimPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 30f
            color = Color.parseColor("#181E29")
        }
        private val rimHighlightPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 3f
            color = Color.parseColor("#455A64")
        }
        private val gripNotchPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 32f
            color = Color.parseColor("#252F40")
        }
        private val topMarkerPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 32f
            color = Color.parseColor("#FF1E27")
        }
        private val spokePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#222B3A")
            strokeWidth = 24f
            strokeCap = Paint.Cap.ROUND
        }
        private val spokeTrimPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#00E5FF")
            strokeWidth = 4f
            strokeCap = Paint.Cap.ROUND
        }
        private val hubOuterPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#121721")
        }
        private val hubRingPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 4f
            color = Color.parseColor("#00E5FF")
        }
        private val hubTextPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE
            textSize = 20f
            letterSpacing = 0.08f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.create(Typeface.DEFAULT_BOLD, Typeface.ITALIC)
        }
        private val valuePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#00E5FF")
            textSize = 15f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.MONOSPACE
        }

        init {
            setLayerType(LAYER_TYPE_SOFTWARE, null)
        }

        fun resetCenter() {
            currentSteer = 0f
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

        @SuppressLint("ClickableViewAccessibility")
        override fun onTouchEvent(event: MotionEvent): Boolean {
            when (event.action) {
                MotionEvent.ACTION_DOWN -> {
                    isTouching = true
                    lastTouchAngleDeg = computeTouchAngle(event.x, event.y)
                    invalidate()
                    return true
                }
                MotionEvent.ACTION_MOVE -> {
                    val currentTouchAngle = computeTouchAngle(event.x, event.y)
                    val delta = normalizeDeltaAngle(currentTouchAngle - lastTouchAngleDeg)
                    lastTouchAngleDeg = currentTouchAngle

                    wheelAngleDeg = (wheelAngleDeg + delta).coerceIn(-MAX_LOCK_DEG, MAX_LOCK_DEG)
                    val rawSteer = (wheelAngleDeg / MAX_LOCK_DEG) * 10f
                    val stepped = (Math.round(rawSteer * 10f) / 10f)

                    if (stepped != currentSteer) {
                        currentSteer = stepped
                        onSteerChanged?.invoke(currentSteer)
                    }
                    invalidate()
                    return true
                }
                MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                    isTouching = false
                    wheelAngleDeg = 0f
                    currentSteer = 0f
                    onSteerChanged?.invoke(0f)
                    invalidate()
                    return true
                }
            }
            return super.onTouchEvent(event)
        }

        override fun onDraw(canvas: Canvas) {
            val cx = width / 2f
            val cy = height / 2f
            val radius = (min(width, height) / 2f - 24f).coerceAtLeast(40f)
            val rimBounds = RectF(cx - radius, cy - radius, cx + radius, cy + radius)

            val activeColor = when {
                abs(currentSteer) < 0.35f -> Color.parseColor("#00E5FF")
                currentSteer < 0 -> Color.parseColor("#FFAB00")
                else -> Color.parseColor("#00FF88")
            }

            canvas.save()
            canvas.rotate(wheelAngleDeg, cx, cy)

            // Outer neon halo when gripped
            if (isTouching) {
                rimGlowPaint.color = activeColor
                canvas.drawCircle(cx, cy, radius, rimGlowPaint)
            }

            // Main steering wheel rim
            canvas.drawCircle(cx, cy, radius, tireRimPaint)

            // Left & right ergonomic thumb grip sections
            canvas.drawArc(rimBounds, 155f, 50f, false, gripNotchPaint)
            canvas.drawArc(rimBounds, -25f, 50f, false, gripNotchPaint)

            // Top-center red racing stripe (like Dr. Driving / GT steering wheels)
            canvas.drawArc(rimBounds, 263f, 14f, false, topMarkerPaint)

            // Rim metallic edge highlights
            canvas.drawCircle(cx, cy, radius + 15f, rimHighlightPaint)
            canvas.drawCircle(cx, cy, radius - 15f, rimHighlightPaint)

            // 3 Racing Spokes (Left, Right, Bottom)
            val hubR = radius * 0.34f
            val spokeAngles = floatArrayOf(180f, 0f, 90f)
            for (deg in spokeAngles) {
                val rad = Math.toRadians(deg.toDouble())
                val sx = (cx + hubR * cos(rad)).toFloat()
                val sy = (cy + hubR * sin(rad)).toFloat()
                val ex = (cx + (radius - 12f) * cos(rad)).toFloat()
                val ey = (cy + (radius - 12f) * sin(rad)).toFloat()
                canvas.drawLine(sx, sy, ex, ey, spokePaint)
                canvas.drawLine(sx, sy, ex, ey, spokeTrimPaint)
            }

            // Center Horn / Apex Hub
            canvas.drawCircle(cx, cy, hubR, hubOuterPaint)
            hubRingPaint.color = activeColor
            canvas.drawCircle(cx, cy, hubR, hubRingPaint)

            canvas.restore()

            // Upright telemetry text inside the center hub
            canvas.drawText("APEX", cx, cy - 2f, hubTextPaint)
            valuePaint.color = activeColor
            canvas.drawText(String.format(Locale.US, "%+.1f", currentSteer), cx, cy + 18f, valuePaint)
        }
    }

    private class RacingPedalView(
        context: Context,
        private val mainLabel: String,
        private val subLabel: String,
        private val idleTopColor: Int,
        private val idleBottomColor: Int,
        private val activeTopColor: Int,
        private val activeBottomColor: Int,
        private val accentColor: Int
    ) : View(context) {

        var isPressedState: Boolean = false
            set(value) {
                field = value
                invalidate()
            }

        private val glowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            maskFilter = BlurMaskFilter(22f, BlurMaskFilter.Blur.NORMAL)
        }
        private val bodyPaint = Paint(Paint.ANTI_ALIAS_FLAG)
        private val borderPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 4f
        }
        private val bevelPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.argb(95, 255, 255, 255)
            strokeWidth = 3f
        }
        private val gripPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.argb(40, 255, 255, 255)
        }
        private val titlePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            textSize = 28f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.create(Typeface.DEFAULT_BOLD, Typeface.ITALIC)
        }
        private val subPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            textSize = 17f
            letterSpacing = 0.12f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.MONOSPACE
        }

        init {
            setLayerType(LAYER_TYPE_SOFTWARE, null)
        }

        override fun onDraw(canvas: Canvas) {
            val pad = 8f
            val pressOffset = if (isPressedState) 5f else 0f
            val rect = RectF(pad, pad + pressOffset, width - pad, height - pad)

            if (isPressedState) {
                glowPaint.color = accentColor
                canvas.drawRoundRect(rect, 22f, 22f, glowPaint)
            }

            val topCol = if (isPressedState) activeTopColor else idleTopColor
            val botCol = if (isPressedState) activeBottomColor else idleBottomColor
            bodyPaint.shader = LinearGradient(
                0f, rect.top, 0f, rect.bottom, topCol, botCol, Shader.TileMode.CLAMP
            )
            canvas.drawRoundRect(rect, 22f, 22f, bodyPaint)

            borderPaint.color = if (isPressedState) Color.WHITE else accentColor
            canvas.drawRoundRect(rect, 22f, 22f, borderPaint)
            canvas.drawLine(rect.left + 20f, rect.top + 3f, rect.right - 20f, rect.top + 3f, bevelPaint)

            val slotW = width * 0.45f
            val leftSlot = (width - slotW) / 2f
            for (i in 0..2) {
                val yTop = rect.top + 20f + i * 10f
                canvas.drawRoundRect(RectF(leftSlot, yTop, leftSlot + slotW, yTop + 4f), 3f, 3f, gripPaint)
            }

            titlePaint.color = if (isPressedState) Color.parseColor("#080C10") else Color.WHITE
            subPaint.color = if (isPressedState) Color.parseColor("#080C10") else accentColor

            canvas.drawText(mainLabel, width / 2f, rect.centerY() + 12f, titlePaint)
            canvas.drawText(subLabel, width / 2f, rect.bottom - 18f, subPaint)
        }
    }

    private class EmergencyStopView(context: Context) : View(context) {
        private var isFlashing = false
        private val glowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#FF1744")
            maskFilter = BlurMaskFilter(26f, BlurMaskFilter.Blur.NORMAL)
        }
        private val bodyPaint = Paint(Paint.ANTI_ALIAS_FLAG)
        private val ringPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            strokeWidth = 5f
            color = Color.parseColor("#FF8A80")
        }
        private val hazardPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.argb(45, 0, 0, 0)
        }
        private val textPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE
            textSize = 26f
            textAlign = Paint.Align.CENTER
            typeface = Typeface.DEFAULT_BOLD
        }
        private val subPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.parseColor("#FFCDD2")
            textSize = 15f
            letterSpacing = 0.1f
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
            val pad = 12f
            val rect = RectF(pad, pad, width - pad, height - pad)

            glowPaint.alpha = if (isFlashing) 255 else 150
            canvas.drawRoundRect(rect, 30f, 30f, glowPaint)

            bodyPaint.shader = LinearGradient(
                0f, rect.top, 0f, rect.bottom,
                if (isFlashing) Color.parseColor("#FF5252") else Color.parseColor("#E50914"),
                Color.parseColor("#7F0000"),
                Shader.TileMode.CLAMP
            )
            canvas.drawRoundRect(rect, 30f, 30f, bodyPaint)

            canvas.save()
            val clipPath = Path().apply { addRoundRect(rect, 30f, 30f, Path.Direction.CW) }
            canvas.clipPath(clipPath)
            var x = -height.toFloat()
            while (x < width + height) {
                val stripe = Path().apply {
                    moveTo(x, height.toFloat())
                    lineTo(x + 22f, height.toFloat())
                    lineTo(x + 22f + height, 0f)
                    lineTo(x + height, 0f)
                    close()
                }
                canvas.drawPath(stripe, hazardPaint)
                x += 56f
            }
            canvas.restore()

            canvas.drawRoundRect(rect, 30f, 30f, ringPaint)

            canvas.drawText("EMERGENCY", width / 2f, rect.centerY() - 6f, textPaint)
            canvas.drawText("STOP", width / 2f, rect.centerY() + 24f, textPaint)
            canvas.drawText("KILL 0,0,0", width / 2f, rect.bottom - 18f, subPaint)
        }
    }
}
