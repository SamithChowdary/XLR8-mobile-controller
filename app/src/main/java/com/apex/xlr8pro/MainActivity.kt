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
        private const val TARGET_SSID = "team_apex"
        private const val TARGET_PASS = "apexteam"
        private const val SEND_INTERVAL_MS = 50L
        private const val PERMISSION_REQ_CODE = 101
    }

    @Volatile private var throttleState = 0
    @Volatile private var steeringValue = 0.0f
    @Volatile private var isConnected = false
    @Volatile private var isEmergencyStopped = false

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
    private lateinit var connectBtn: Button
    private lateinit var disconnectBtn: Button
    private lateinit var estopBtn: EmergencyStopView
    private lateinit var reverseBtn: RacingPedalView
    private lateinit var accelBtn: RacingPedalView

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

        val centerHud = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
