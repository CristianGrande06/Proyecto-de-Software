"""
Sistema de Detección de Disponibilidad de Parqueaderos de Visitantes
Conjunto Residencial Altamorada I - Implementación Orientada a Objetos (Python 3)
Autor: Cristian Fernando Grande Castro
Transcripción POO del Prototipo Funcional Evolutivo (MVP - 20 cupos)
Cumplimiento Ley 1581 de 2012: Procesamiento en memoria volátil sin persistencia de imágenes.
"""

from abc import ABC, abstractmethod
from dataclasses import dataclass
from datetime import datetime
from typing import List, Tuple, Optional
import csv
import random
import tkinter as tk
from tkinter import ttk, filedialog, messagebox
from PIL import Image, ImageDraw, ImageStat, ImageTk

# Intentar carga opcional de OpenCV para cámaras locales o flujos RTSP de CCTV
try:
    import cv2
    OPENCV_DISPONIBLE = True
except ImportError:
    OPENCV_DISPONIBLE = False


@dataclass
class ZonaAnalisis:
    """Representa los parámetros geométricos porcentuales de la grilla de parqueo (RF2)."""
    x_pct: float = 4.0
    y_pct: float = 28.0
    ancho_pct: float = 92.0
    alto_pct: float = 66.0
    filas: int = 4
    columnas: int = 5


@dataclass
class EventoCambio:
    """Entidad inmutable que registra una transición de estado de un parqueadero (RF6)."""
    hora: str
    codigo_cupo: str
    nuevo_estado: str


class CupoParqueadero:
    """
    Modela un parqueadero individual de visitantes (P01 a P20).
    Encapsula su referencia cromática de calibración y la histéresis de confirmación.
    """

    def __init__(self, indice: int, fila: int, columna: int, lecturas_confirmacion: int = 3):
        self.indice: int = indice
        self.codigo: str = f"P{indice + 1:02d}"
        self.fila: int = fila
        self.columna: int = columna
        self._ocupado: bool = False
        self._rgb_referencia: Tuple[float, float, float] = (70.0, 92.0, 82.0)
        self._contador_pendiente: int = 0
        self._lecturas_confirmacion: int = lecturas_confirmacion
        self.ultima_diferencia: float = 0.0

    @property
    def ocupado(self) -> bool:
        return self._ocupado

    @property
    def texto_estado(self) -> str:
        return "Ocupado" if self._ocupado else "Libre"

    def fijar_referencia(self, rgb_vacio: Tuple[float, float, float]) -> None:
        """Guarda la firma RGB del pavimento vacío durante la calibración (RF3)."""
        self._rgb_referencia = rgb_vacio
        self._ocupado = False
        self._contador_pendiente = 0

    def calcular_rectangulo(
        self, ancho_img: int, alto_img: int, zona: ZonaAnalisis
    ) -> Tuple[int, int, int, int]:
        """Calcula las coordenadas en píxeles (x1, y1, x2, y2) del cupo en el fotograma."""
        zx = (zona.x_pct / 100.0) * ancho_img
        zy = (zona.y_pct / 100.0) * alto_img
        zw = (zona.ancho_pct / 100.0) * ancho_img
        zh = (zona.alto_pct / 100.0) * alto_img

        ancho_celda = zw / zona.columnas
        alto_celda = zh / zona.filas

        x1 = int(zx + self.columna * ancho_celda)
        y1 = int(zy + self.fila * alto_celda)
        x2 = int(x1 + ancho_celda - 4)
        y2 = int(y1 + alto_celda - 4)
        return (x1, y1, max(x1 + 10, x2), max(y1 + 10, y2))

    def evaluar_muestra_rgb(
        self,
        rgb_actual: Tuple[float, float, float],
        factor_brillo: float,
        umbral: float,
    ) -> bool:
        """
        Compara los tres canales RGB compensados por brillo global frente a la referencia (RF4, RNF4).
        Retorna True únicamente si se confirma un cambio real tras N lecturas consecutivas.
        """
        r_comp = rgb_actual[0] * factor_brillo
        g_comp = rgb_actual[1] * factor_brillo
        b_comp = rgb_actual[2] * factor_brillo

        dif_r = abs(r_comp - self._rgb_referencia[0])
        dif_g = abs(g_comp - self._rgb_referencia[1])
        dif_b = abs(b_comp - self._rgb_referencia[2])
        self.ultima_diferencia = (dif_r + dif_g + dif_b) / 3.0

        deteccion_instantanea = self.ultima_diferencia >= umbral

        if deteccion_instantanea != self._ocupado:
            self._contador_pendiente += 1
            if self._contador_pendiente >= self._lecturas_confirmacion:
                self._ocupado = deteccion_instantanea
                self._contador_pendiente = 0
                return True
        else:
            self._contador_pendiente = 0

        return False


class FuenteImagen(ABC):
    """Clase base abstracta para desacoplar el origen del video del motor de detección."""

    @abstractmethod
    def obtener_fotograma(self, zona: ZonaAnalisis) -> Image.Image:
        """Entrega el fotograma actual en memoria RAM como objeto PIL.Image."""
        pass

    def liberar(self) -> None:
        """Libera descriptores de hardware si aplica."""
        pass


class EscenaDemostracion(FuenteImagen):
    """
    Implementa la escena sintética interactiva de 20 cupos para pruebas sin cámara real (RF8).
    Incluye vehículos de distinta luminosidad cromática y control de iluminación ambiental.
    """

    PALETA_VEHICULOS = [
        (165, 52, 42),    # Rojo oscuro
        (65, 86, 138),    # Azul grisáceo
        (214, 182, 174),  # Beige claro
        (82, 98, 56),     # Verde oliva
        (206, 138, 44),   # Ámbar / amarillo ocre
        (110, 74, 78),    # Vinotinto grisáceo
    ]

    def __init__(self, ancho: int = 640, alto: int = 380, total_cupos: int = 20):
        self.ancho = ancho
        self.alto = alto
        self.factor_iluminacion: float = 1.0
        self.vehiculos: List[Optional[Tuple[int, int, int]]] = [None] * total_cupos

    def vaciar_todos(self) -> None:
        for i in range(len(self.vehiculos)):
            self.vehiculos[i] = None

    def poblar_inicial(self) -> None:
        indices_ocupados = [0, 3, 6, 9, 12, 15, 18]
        self.vaciar_todos()
        for idx in indices_ocupados:
            if idx < len(self.vehiculos):
                self.vehiculos[idx] = random.choice(self.PALETA_VEHICULOS)

    def simular_movimientos(self, cantidad_cambios: int = 5) -> None:
        indices = random.sample(range(len(self.vehiculos)), k=min(cantidad_cambios, len(self.vehiculos)))
        for idx in indices:
            if self.vehiculos[idx] is None:
                self.vehiculos[idx] = random.choice(self.PALETA_VEHICULOS)
            else:
                self.vehiculos[idx] = None

    def alternar_cupo(self, indice: int) -> None:
        if 0 <= indice < len(self.vehiculos):
            if self.vehiculos[indice] is None:
                self.vehiculos[indice] = random.choice(self.PALETA_VEHICULOS)
            else:
                self.vehiculos[indice] = None

    def _aplicar_luz(self, color: Tuple[int, int, int]) -> Tuple[int, int, int]:
        return tuple(max(0, min(255, int(c * self.factor_iluminacion))) for c in color)

    def obtener_fotograma(self, zona: ZonaAnalisis) -> Image.Image:
        img = Image.new("RGB", (self.ancho, self.alto), self._aplicar_luz((74, 82, 86)))
        dibujo = ImageDraw.Draw(img)

        dibujo.rectangle([0, 0, self.ancho, int(self.alto * 0.20)], fill=self._aplicar_luz((118, 129, 98)))

        zx = (zona.x_pct / 100.0) * self.ancho
        zy = (zona.y_pct / 100.0) * self.alto
        zw = (zona.ancho_pct / 100.0) * self.ancho
        zh = (zona.alto_pct / 100.0) * self.alto
        ancho_celda = zw / zona.columnas
        alto_celda = zh / zona.filas

        for fila in range(zona.filas):
            for col in range(zona.columnas):
                idx = fila * zona.columnas + col
                x1 = int(zx + col * ancho_celda)
                y1 = int(zy + fila * alto_celda)
                x2 = int(x1 + ancho_celda - 4)
                y2 = int(y1 + alto_celda - 4)

                dibujo.rectangle([x1, y1, x2, y2], fill=self._aplicar_luz((69, 92, 82)))

                color_auto = self.vehiculos[idx] if idx < len(self.vehiculos) else None
                if color_auto is not None:
                    mx = int((x2 - x1) * 0.16)
                    my = int((y2 - y1) * 0.18)
                    dibujo.rounded_rectangle(
                        [x1 + mx, y1 + my, x2 - mx, y2 - my],
                        radius=6,
                        fill=self._aplicar_luz(color_auto),
                    )
                    dibujo.rectangle(
                        [x1 + mx + 8, y1 + my + 6, x2 - mx - 8, y2 - my - 6],
                        outline=self._aplicar_luz((42, 48, 52)),
                        width=3,
                    )
        return img


class FuenteArchivoCamara(FuenteImagen):
    """
    Gestiona la captura desde una fotografía estática, un archivo de video exportado
    o una cámara conectada (USB / flujo RTSP del sistema CCTV existente) (RF1).
    """

    def __init__(self, ancho: int = 640, alto: int = 380):
        self.ancho = ancho
        self.alto = alto
        self._imagen_estatica: Optional[Image.Image] = None
        self._captura_cv = None

    def cargar_imagen(self, ruta: str) -> None:
        self.liberar()
        img = Image.open(ruta).convert("RGB")
        self._imagen_estatica = img.resize((self.ancho, self.alto))

    def conectar_video_o_camara(self, origen) -> None:
        if not OPENCV_DISPONIBLE:
            raise RuntimeError("Instale opencv-python para conectar video o cámaras en vivo.")
        self.liberar()
        self._captura_cv = cv2.VideoCapture(origen)
        if not self._captura_cv.isOpened():
            raise RuntimeError(f"No fue posible abrir la fuente de video: {origen}")

    def obtener_fotograma(self, zona: ZonaAnalisis) -> Image.Image:
        if self._captura_cv is not None and OPENCV_DISPONIBLE:
            ok, frame = self._captura_cv.read()
            if not ok:
                self._captura_cv.set(cv2.CAP_PROP_POS_FRAMES, 0)
                ok, frame = self._captura_cv.read()
            if ok:
                frame_rgb = cv2.cvtColor(frame, cv2.COLOR_BGR2RGB)
                return Image.fromarray(frame_rgb).resize((self.ancho, self.alto))

        if self._imagen_estatica is not None:
            return self._imagen_estatica.copy()

        return Image.new("RGB", (self.ancho, self.alto), (60, 65, 70))

    def liberar(self) -> None:
        if self._captura_cv is not None:
            self._captura_cv.release()
            self._captura_cv = None


class GestorRegistroCSV:
    """Administra en memoria el historial cronológico de cambios y su exportación CSV (RF6, RF7)."""

    def __init__(self, max_registros: int = 500):
        self._eventos: List[EventoCambio] = []
        self._max_registros = max_registros

    def registrar_evento(self, codigo_cupo: str, nuevo_estado: str) -> EventoCambio:
        hora_actual = datetime.now().strftime("%H:%M:%S")
        evento = EventoCambio(hora=hora_actual, codigo_cupo=codigo_cupo, nuevo_estado=nuevo_estado)
        self._eventos.insert(0, evento)
        if len(self._eventos) > self._max_registros:
            self._eventos.pop()
        return evento

    def obtener_recientes(self, limite: int = 12) -> List[EventoCambio]:
        return self._eventos[:limite]

    def exportar_csv(self, ruta_destino: str) -> int:
        with open(ruta_destino, mode="w", newline="", encoding="utf-8-sig") as archivo:
            escritor = csv.writer(archivo)
            escritor.writerow(["Hora", "Cupo", "Estado"])
            for ev in self._eventos:
                escritor.writerow([ev.hora, ev.codigo_cupo, ev.nuevo_estado])
        return len(self._eventos)


class DetectorDisponibilidad:
    """
    Clase coordinadora del dominio. Compone los 20 objetos CupoParqueadero,
    ejecuta la calibración de referencia y procesa cada fotograma sin almacenarlo (RNF1).
    """

    def __init__(self, zona: Optional[ZonaAnalisis] = None, umbral_inicial: float = 14.0):
        self.zona: ZonaAnalisis = zona if zona is not None else ZonaAnalisis()
        self.umbral: float = umbral_inicial
        self._brillo_global_ref: float = 85.0
        self.calibrado: bool = False
        self.cupos: List[CupoParqueadero] = []
        self._construir_grilla()

    def _construir_grilla(self) -> None:
        self.cupos.clear()
        indice = 0
        for f in range(self.zona.filas):
            for c in range(self.zona.columnas):
                self.cupos.append(CupoParqueadero(indice=indice, fila=f, columna=c))
                indice += 1

    @staticmethod
    def _promedio_rgb_region(img: Image.Image, rect: Tuple[int, int, int, int]) -> Tuple[float, float, float]:
        x1, y1, x2, y2 = rect
        margen_x = max(2, int((x2 - x1) * 0.12))
        margen_y = max(2, int((y2 - y1) * 0.12))
        recorte = img.crop((x1 + margen_x, y1 + margen_y, x2 - margen_x, y2 - margen_y))
        medias = ImageStat.Stat(recorte).mean
        return (medias[0], medias[1], medias[2])

    @staticmethod
    def _brillo_global(img: Image.Image) -> float:
        medias = ImageStat.Stat(img).mean
        return (medias[0] + medias[1] + medias[2]) / 3.0

    def calibrar_referencia(self, fotograma_vacio: Image.Image) -> None:
        ancho, alto = fotograma_vacio.size
        self._brillo_global_ref = max(1.0, self._brillo_global(fotograma_vacio))
        for cupo in self.cupos:
            rect = cupo.calcular_rectangulo(ancho, alto, self.zona)
            rgb_celda = self._promedio_rgb_region(fotograma_vacio, rect)
            cupo.fijar_referencia(rgb_celda)
        self.calibrado = True

    def analizar_fotograma(self, fotograma: Image.Image) -> List[CupoParqueadero]:
        if not self.calibrado:
            return []

        ancho, alto = fotograma.size
        brillo_actual = max(1.0, self._brillo_global(fotograma))
        factor_brillo = self._brillo_global_ref / brillo_actual

        cambios_confirmados: List[CupoParqueadero] = []
        for cupo in self.cupos:
            rect = cupo.calcular_rectangulo(ancho, alto, self.zona)
            rgb_actual = self._promedio_rgb_region(fotograma, rect)
            if cupo.evaluar_muestra_rgb(rgb_actual, factor_brillo, self.umbral):
                cambios_confirmados.append(cupo)

        return cambios_confirmados

    @property
    def total_libres(self) -> int:
        return sum(1 for c in self.cupos if not c.ocupado)

    @property
    def total_cupos(self) -> int:
        return len(self.cupos)


class AplicacionParqueaderosGUI:
    """
    Interfaz gráfica orientada a objetos para el personal de portería y administración (RF5, RNF3).
    Replica y amplía el tablero visual validado en la Actividad 4 con actualización cada 500 ms.
    """

    INTERVALO_MS = 500

    def __init__(self, raiz: tk.Tk):
        self.raiz = raiz
        self.raiz.title("Disponibilidad de Parqueaderos de Visitantes - Altamorada I (POO)")
        self.raiz.geometry("1120x690")
        self.raiz.configure(bg="#f1f5f9")

        self.detector = DetectorDisponibilidad()
        self.registro = GestorRegistroCSV()
        self.escena_demo = EscenaDemostracion()
        self.fuente_externa = FuenteArchivoCamara()
        self.fuente_activa: FuenteImagen = self.escena_demo

        self._imagen_tk: Optional[ImageTk.PhotoImage] = None
        self._tarjetas_cupo: List[tk.Label] = []

        self._construir_interfaz()
        self._inicializar_demostracion_calibrada()
        self._ejecutar_ciclo_deteccion()

    def _construir_interfaz(self) -> None:
        encabezado = tk.Frame(self.raiz, bg="#ffffff", padx=18, pady=10, relief="flat")
        encabezado.pack(fill="x", side="top")
        tk.Label(
            encabezado,
            text="Disponibilidad de parqueaderos de visitantes",
            font=("Segoe UI", 15, "bold"),
            bg="#ffffff",
            fg="#0f172a",
        ).pack(anchor="w")
        tk.Label(
            encabezado,
            text="Implementación POO Python 3 · Conjunto Residencial Altamorada I · 20 cupos de visitantes",
            font=("Segoe UI", 9),
            bg="#ffffff",
            fg="#64748b",
        ).pack(anchor="w")

        contenedor = tk.Frame(self.raiz, bg="#f1f5f9", padx=14, pady=12)
        contenedor.pack(fill="both", expand=True)

        panel_izq = tk.Frame(contenedor, bg="#ffffff", padx=14, pady=12, highlightbackground="#cbd5e1", highlightthickness=1)
        panel_izq.pack(side="left", fill="both", expand=True, padx=(0, 8))

        tk.Label(panel_izq, text="VISTA DE LA CÁMARA", font=("Segoe UI", 10, "bold"), bg="#ffffff", fg="#475569").pack(anchor="w")
        self.lienzo_video = tk.Label(panel_izq, bg="#1e293b", cursor="hand2")
        self.lienzo_video.pack(pady=8)
        self.lienzo_video.bind("<Button-1>", self._al_hacer_clic_en_vista)

        fila_botones = tk.Frame(panel_izq, bg="#ffffff")
        fila_botones.pack(fill="x", pady=4)

        self.combo_fuente = ttk.Combobox(
            fila_botones,
            state="readonly",
            values=["Escena de demostración", "Imagen de cámara (archivo)", "Video o cámara local (OpenCV)"],
            width=27,
        )
        self.combo_fuente.current(0)
        self.combo_fuente.pack(side="left", padx=(0, 8))
        self.combo_fuente.bind("<<ComboboxSelected>>", self._cambiar_fuente)

        tk.Button(
            fila_botones,
            text="Calibrar (cupos vacíos)",
            bg="#1d4ed8",
            fg="#ffffff",
            font=("Segoe UI", 9, "bold"),
            relief="flat",
            padx=10,
            pady=4,
            command=self._accion_calibrar,
        ).pack(side="left", padx=4)

        tk.Button(
            fila_botones,
            text="Simular entradas y salidas",
            bg="#e2e8f0",
            fg="#0f172a",
            font=("Segoe UI", 9),
            relief="flat",
            padx=10,
            pady=4,
            command=self._accion_simular,
        ).pack(side="left", padx=4)

        controles = tk.Frame(panel_izq, bg="#ffffff")
        controles.pack(fill="x", pady=8)

        self.var_umbral = tk.DoubleVar(value=14.0)
        self.var_luz = tk.DoubleVar(value=100.0)
        self._crear_slider(controles, "Umbral RGB:", self.var_umbral, 5, 45, 0, 0)
        self._crear_slider(controles, "Iluminación demo (%):", self.var_luz, 40, 130, 0, 1)

        tk.Label(
            panel_izq,
            text="Privacidad (Ley 1581/2012): las imágenes se procesan únicamente en memoria RAM; no se graban ni transmiten.",
            font=("Segoe UI", 8),
            bg="#eff6ff",
            fg="#1e3a8a",
            padx=8,
            pady=5,
        ).pack(fill="x", pady=(6, 0))

        panel_der = tk.Frame(contenedor, bg="#ffffff", padx=14, pady=12, width=410, highlightbackground="#cbd5e1", highlightthickness=1)
        panel_der.pack(side="right", fill="y")
        panel_der.pack_propagate(False)

        tk.Label(panel_der, text="ESTADO ACTUAL", font=("Segoe UI", 10, "bold"), bg="#ffffff", fg="#475569").pack(anchor="w")
        self.lbl_contador = tk.Label(panel_der, text="20 cupos libres de 20", font=("Segoe UI", 20, "bold"), bg="#ffffff", fg="#0f172a")
        self.lbl_contador.pack(anchor="w", pady=(2, 8))

        grilla_ui = tk.Frame(panel_der, bg="#ffffff")
        grilla_ui.pack(fill="x")
        for cupo in self.detector.cupos:
            lbl = tk.Label(
                grilla_ui,
                text=f"{cupo.codigo}\nLibre",
                font=("Segoe UI", 8, "bold"),
                width=9,
                height=2,
                bg="#dcfce7",
                fg="#166534",
                highlightbackground="#22c55e",
                highlightthickness=1,
            )
            lbl.grid(row=cupo.fila, column=cupo.columna, padx=3, pady=3)
            self._tarjetas_cupo.append(lbl)

        self.lbl_estado_ciclo = tk.Label(panel_der, text="Última actualización: --:--:--", font=("Segoe UI", 8), bg="#ffffff", fg="#64748b")
        self.lbl_estado_ciclo.pack(anchor="w", pady=(6, 10))

        tk.Label(panel_der, text="REGISTRO DE CAMBIOS", font=("Segoe UI", 10, "bold"), bg="#ffffff", fg="#475569").pack(anchor="w")
        self.tabla_historial = ttk.Treeview(panel_der, columns=("hora", "cupo", "estado"), show="headings", height=7)
        self.tabla_historial.heading("hora", text="Hora")
        self.tabla_historial.heading("cupo", text="Cupo")
        self.tabla_historial.heading("estado", text="Estado")
        self.tabla_historial.column("hora", width=95)
        self.tabla_historial.column("cupo", width=75)
        self.tabla_historial.column("estado", width=120)
        self.tabla_historial.pack(fill="x", pady=4)

        tk.Button(
            panel_der,
            text="Descargar registro (CSV)",
            bg="#0f172a",
            fg="#ffffff",
            font=("Segoe UI", 9),
            relief="flat",
            padx=10,
            pady=5,
            command=self._accion_exportar_csv,
        ).pack(anchor="w", pady=6)

    def _crear_slider(self, padre: tk.Frame, titulo: str, variable: tk.DoubleVar, minimo: int, maximo: int, fila: int, col: int) -> None:
        marco = tk.Frame(padre, bg="#ffffff", padx=6)
        marco.grid(row=fila, column=col, sticky="ew")
        padre.columnconfigure(col, weight=1)
        tk.Label(marco, text=titulo, font=("Segoe UI", 8), bg="#ffffff", fg="#334155").pack(anchor="w")
        tk.Scale(marco, variable=variable, from_=minimo, to=maximo, orient="horizontal", bg="#ffffff", highlightthickness=0).pack(fill="x")

    def _inicializar_demostracion_calibrada(self) -> None:
        self.escena_demo.vaciar_todos()
        fotograma_vacio = self.escena_demo.obtener_fotograma(self.detector.zona)
        self.detector.calibrar_referencia(fotograma_vacio)
        self.escena_demo.poblar_inicial()

    def _cambiar_fuente(self, _evento=None) -> None:
        seleccion = self.combo_fuente.current()
        if seleccion == 0:
            self.fuente_activa = self.escena_demo
        elif seleccion == 1:
            ruta = filedialog.askopenfilename(
                title="Seleccionar imagen de la zona de parqueo",
                filetypes=[("Imágenes", "*.png *.jpg *.jpeg *.bmp")]
            )
            if ruta:
                self.fuente_externa.cargar_imagen(ruta)
                self.fuente_activa = self.fuente_externa
            else:
                self.combo_fuente.current(0)
        elif seleccion == 2:
            try:
                self.fuente_externa.conectar_video_o_camara(0)
                self.fuente_activa = self.fuente_externa
            except Exception as err:
                messagebox.showwarning("Fuente de video", str(err))
                self.combo_fuente.current(0)

    def _accion_calibrar(self) -> None:
        if self.fuente_activa is self.escena_demo:
            self.escena_demo.vaciar_todos()
        fotograma = self.fuente_activa.obtener_fotograma(self.detector.zona)
        self.detector.calibrar_referencia(fotograma)

    def _accion_simular(self) -> None:
        if self.fuente_activa is self.escena_demo:
            self.escena_demo.simular_movimientos()

    def _al_hacer_clic_en_vista(self, evento) -> None:
        if self.fuente_activa is not self.escena_demo:
            return
        for cupo in self.detector.cupos:
            x1, y1, x2, y2 = cupo.calcular_rectangulo(self.escena_demo.ancho, self.escena_demo.alto, self.detector.zona)
            if x1 <= evento.x <= x2 and y1 <= evento.y <= y2:
                self.escena_demo.alternar_cupo(cupo.indice)
                break

    def _accion_exportar_csv(self) -> None:
        ruta = filedialog.asksaveasfilename(
            defaultextension=".csv",
            initialfile="registro_parqueaderos_altamorada.csv",
            filetypes=[("Archivo CSV", "*.csv")]
        )
        if ruta:
            total = self.registro.exportar_csv(ruta)
            messagebox.showinfo("Exportación completada", f"Se exportaron {total} registros al archivo CSV.")

    def _dibujar_superposicion(self, fotograma: Image.Image) -> Image.Image:
        vista = fotograma.copy()
        dibujo = ImageDraw.Draw(vista)
        ancho, alto = vista.size
        for cupo in self.detector.cupos:
            x1, y1, x2, y2 = cupo.calcular_rectangulo(ancho, alto, self.detector.zona)
            color_borde = (239, 68, 68) if cupo.ocupado else (34, 197, 94)
            dibujo.rectangle([x1, y1, x2, y2], outline=color_borde, width=2)
            dibujo.text((x1 + 5, y1 + 4), cupo.codigo, fill=(255, 255, 255))
        return vista

    def _actualizar_tablero(self, cambios: List[CupoParqueadero]) -> None:
        self.lbl_contador.configure(text=f"{self.detector.total_libres} cupos libres de {self.detector.total_cupos}")
        for idx, cupo in enumerate(self.detector.cupos):
            tarjeta = self._tarjetas_cupo[idx]
            if cupo.ocupado:
                tarjeta.configure(text=f"{cupo.codigo}\nOcupado", bg="#fee2e2", fg="#991b1b", highlightbackground="#ef4444")
            else:
                tarjeta.configure(text=f"{cupo.codigo}\nLibre", bg="#dcfce7", fg="#166534", highlightbackground="#22c55e")

        for cupo_cambiado in cambios:
            self.registro.registrar_evento(cupo_cambiado.codigo, cupo_cambiado.texto_estado)

        if cambios:
            for item in self.tabla_historial.get_children():
                self.tabla_historial.delete(item)
            for ev in self.registro.obtener_recientes(12):
                self.tabla_historial.insert("", "end", values=(ev.hora, ev.codigo_cupo, ev.nuevo_estado))

        hora_str = datetime.now().strftime("%H:%M:%S")
        self.lbl_estado_ciclo.configure(text=f"Última actualización: {hora_str} · intervalo {self.INTERVALO_MS} ms")

    def _ejecutar_ciclo_deteccion(self) -> None:
        self.detector.umbral = float(self.var_umbral.get())
        self.escena_demo.factor_iluminacion = float(self.var_luz.get()) / 100.0

        fotograma = self.fuente_activa.obtener_fotograma(self.detector.zona)
        cambios = self.detector.analizar_fotograma(fotograma)

        vista_anotada = self._dibujar_superposicion(fotograma)
        self._imagen_tk = ImageTk.PhotoImage(vista_anotada)
        self.lienzo_video.configure(image=self._imagen_tk)

        self._actualizar_tablero(cambios)
        self.raiz.after(self.INTERVALO_MS, self._ejecutar_ciclo_deteccion)


if __name__ == "__main__":
    ventana_principal = tk.Tk()
    app = AplicacionParqueaderosGUI(ventana_principal)
    ventana_principal.mainloop()