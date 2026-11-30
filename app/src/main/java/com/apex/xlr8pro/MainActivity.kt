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
import kotlin.math.sin
import kotlin.math.sqrt

class MainActivity : AppCompatActivity(), SensorEventListener {

    companion object {
        private const val TARGET_IP = "192.168.4.1"
        private const val TARGET_PORT = 80
        private const val TARGET_SSID = "apex_team"
        private const val TARGET_PASS = "teamapex"
        private const val SEND_INTERVAL_MS = 50L // 20 Hz (20 times per second)
        private const val PERMISSION_REQ_CODE = 101
    }

    // Control state
    @Volatile private var throttleState = 0 // +10 accel, -10 reverse, 0 neutral
    @Volatile private var steeringValue = 0.0f // -10.0 to +10.0
    @Volatile private var isConnected = false
    @Volatile private var isEmergencyStopped = false

    // Networking
    private var udpSocket: DatagramSocket? = null
    private var boundNetwork: Network? = null
    private var networkCallback: ConnectivityManager.NetworkCallback? = null
    private val netExecutor = Executors.newSingleThreadExecutor()
    private val loopHandler = Handler(Looper.getMainLooper())

    // Sensors
    private lateinit var sensorManager: SensorManager
    private var accelerometer: Sensor? = null
    private var filteredSteering = 0.0f

    // UI Elements
    private lateinit var statusLedView: GlowingLedView
    private lateinit var statusText: TextView
    private lateinit var qualityText: TextView
    private lateinit var signalBarsView: SignalBarsView
    private lateinit var ssidText: TextView
    private lateinit var telemetryText: TextView
    private lateinit var steeringGauge: SteeringTelemetryGauge
    private lateinit var connectBtn: Button
    private lateinit var disconnectBtn: Button
    private lateinit var estopBtn: EmergencyStopView
    private lateinit var reverseBtn: RacingPedalView
    private lateinit var accelBtn: RacingPedalView

    // Screen OFF receiver for immediate safety stop
    private val screenOffReceiver = object : BroadcastReceiver() {
        override fun onReceive(context: Context?, intent: Intent?) {
            if (intent?.action == Intent.ACTION_SCREEN_OFF) {
                triggerImmediateNeutral("SCREEN OFF")
            }
        }
    }

    // 20 Hz Control Loop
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

        // ================= TOP TELEMETRY & CONNECTION HUD =================
        val topBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            background = createGlassHudPanel("#141923", "#2E3A4E", 18f)
            setPadding(28, 14, 28, 14)
            elevation = 12f
        }

        // Brand Identity Block
        val titleCol = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1.25f)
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

        // Center Status + Glowing LED + Signal Bars
        val statusCol = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1.35f)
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

        // Connect / Disconnect Metallic Action Buttons
        val btnCol = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.END
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1.25f)
        }
        connectBtn = Button(this).apply {
            text = "CONNECT"
            setTextColor(Color.parseColor("#05140B"))
            textSize = 12.5f
            letterSpacing = 0.05f
            typeface = Typeface.DEFAULT_BOLD
            background = createMetallicButtonDrawable("#00FF88", "#00B85C", "#80FFCC", 14f)
            setPadding(28, 10, 28, 10)
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { rightMargin = 14 }
            setOnClickListener { connectToApexWifi() }
        }
        disconnectBtn = Button(this).apply {
            text = "DISCONNECT"
            setTextColor(Color.parseColor("#E0E6ED"))
            textSize = 12.5f
            letterSpacing = 0.05f
            typeface = Typeface.DEFAULT_BOLD
            background = createMetallicButtonDrawable("#2B3445", "#19202B", "#4F5E7A", 14f)
            setPadding(24, 10, 24, 10)
            setOnClickListener { disconnectFromCar() }
        }
        btnCol.addView(connectBtn)
        btnCol.addView(disconnectBtn)

        topBar.addView(titleCol)
        topBar.addView(statusCol)
        topBar.addView(btnCol)
        mainLayout.addView(topBar)

        // ================= CENTER STEERING ARC GAUGE & LIVE PACKET HUD =================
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

        // ================= BOTTOM RACING CONTROLS (3D PEDALS + HAZARD E-STOP) =================
        val bottomControls = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.BOTTOM
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            )
        }

        // 1. Bottom-Left Large Machined Pedal: REVERSE / BRAKE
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
            setOnTouchListener { _, event ->
                when (event.action) {
                    MotionEvent.ACTION_DOWN -> {
                        isEmergencyStopped = false
                        throttleState = -10
                        isPressedState = true
                        vibratePulse(30)
                        true
                    }
                    MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                        throttleState = 0
                        isPressedState = false
                        val gy = if (abs(steeringValue) < 0.35f) 0f else steeringValue
                        sendUdpPacket(String.format(Locale.US, "0,%.1f,0", gy))
                        true
                    }
                    else -> false
                }
            }
        }

        // Center-Bottom Large Red Button: EMERGENCY STOP
        estopBtn = EmergencyStopView(this).apply {
            layoutParams = LinearLayout.LayoutParams(0, 225, 0.95f).apply {
                leftMargin = 28
                rightMargin = 28
            }
            setOnClickListener { triggerEmergencyStop() }
        }

        // 2. Bottom-Right Large Machined Pedal: ACCELERATOR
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
            setOnTouchListener { _, event ->
                when (event.action) {
                    MotionEvent.ACTION_DOWN -> {
                        isEmergencyStopped = false
                        throttleState = 10
                        isPressedState = true
                        vibratePulse(30)
                        true
                    }
                    MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                        throttleState = 0
                        isPressedState = false
                        val gy = if (abs(steeringValue) < 0.35f) 0f else steeringValue
                        sendUdpPacket(String.format(Locale.US, "0,%.1f,0", gy))
                        true
                    }
                    else -> false
                }
            }
        }

        bottomControls.addView(reverseBtn)
        bottomControls.addView(estopBtn)
        bottomControls.addView(accelBtn)
        mainLayout.addView(bottomControls)

        root.addView(mainLayout)
        setContentView(root)
    }

    // ================= WIFI & SOCKET CONNECTION WORKFLOW =================
    private fun connectToApexWifi() {
        isEmergencyStopped = false
        val cm = getSystemService(Context.CONNECTIVITY_SERVICE) as ConnectivityManager

        val currentSsid = getCurrentWifiSsid()
        if (currentSsid == TARGET_SSID) {
            bindExistingWifiNetwork(cm)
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

    private fun bindExistingWifiNetwork(cm: ConnectivityManager) {
        @Suppress("DEPRECATION")
        for (network in cm.allNetworks) {
            val caps = cm.getNetworkCapabilities(network)
            if (caps != null && caps.hasTransport(NetworkCapabilities.TRANSPORT_WIFI)) {
                boundNetwork = network
                cm.bindProcessToNetwork(network)
                setupUdpSocket(network)
                isConnected = true
                updateConnectionUI(true, TARGET_SSID)
                return
            }
        }
        updateConnectionUI(false, "VERIFY WIFI: $TARGET_SSID")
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

    // ================= EMERGENCY STOP & SAFETY =================
    private fun triggerEmergencyStop() {
        isEmergencyStopped = true
        throttleState = 0
        reverseBtn.isPressedState = false
        accelBtn.isPressedState = false
        estopBtn.pulseTrigger()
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

    // ================= TILT STEERING SENSOR =================
    override fun onSensorChanged(event: SensorEvent?) {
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
        val tiltAngleDeg = Math.toDegrees(atan2(lateralG.toDouble(), norm.toDouble())).toFloat()

        val maxTiltDeg = 35.0f
        val rawSteer = ((tiltAngleDeg / maxTiltDeg) * 10.0f).coerceIn(-10.0f, 10.0f)

        filteredSteering = filteredSteering + 0.35f * (rawSteer - filteredSteering)
        steeringValue = (Math.round(filteredSteering * 10f) / 10f)

        val displaySteer = if (abs(steeringValue) < 0.35f) 0f else steeringValue
        steeringGauge.updateSteering(displaySteer)
    }

    override fun onAccuracyChanged(sensor: Sensor?, accuracy: Int) {}

    // ================= LIFECYCLE SAFETY HOOKS =================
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

    // ================= HELPERS & RACING VISUALS =================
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
        qualityText.text = "SIGNAL: $qualityLabel \vert{} SSID:$ssid"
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

    // ================= PROCEDURAL 3D CARBON & METALLIC SHADERS =================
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
            corner
