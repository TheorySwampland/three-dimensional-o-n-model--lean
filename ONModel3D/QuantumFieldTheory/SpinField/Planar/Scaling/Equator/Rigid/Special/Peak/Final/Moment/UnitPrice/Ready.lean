module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Perturb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Guard.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Direction.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Window.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Envelope

/-! The three radii used for a real change, an exterior estimate, and transfer to the derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

def profile (F : Frame) (w : Window) (ω : Point 2 → ℝ) := F.source (cut w.f) ω

def radius (ρ L : ℝ) (c x : Point 2) := ρ⁻¹ * depth x * L * depth c

def medium (K C : ℝ) (L : ℝ) (c : Point 2) := K*(L*depth c)^C

def light (K C p ρ L : ℝ) := K*L^C * ρ^(-2*p)
def safe (K C p ρ L : ℝ) (c : Point 2) := medium K C L c * ρ^(-2*p)
def high (K C ρ L : ℝ) (c x : Point 2) := K * radius ρ L c x ^ C

def Small (K C : ℝ) (ρ L : ℝ) (c x : Point 2) :=
  medium K C L c * ρ^(-(1/100:ℝ)) * depth x^(3/2:ℝ)

def Outer (F : Frame) (w : Window) (a m K C : ℝ) :=
  ∀ ρ L c x, Range 1 ρ L c x m → ∀ ω g, Shape 1 ρ L c ω → Test 1 x g →
    0 ≤ g → ∀ t ∈ Icc (0:ℝ) 1, ∀ R ≥ medium K C L c, ∀ J, (∀ z, |J z| ≤ 1) →
    ∀ i, medium K C L c ≤ depth x →
    |reading F w a (affine (profile F w ω) g t) ω (Trim.late F R J) i| ≤ Small K C ρ L c x

def Remote (F : Frame) (w : Window) (a m K C E α : ℝ) :=
  ∀ ρ L c x, Range 1 ρ L c x m → ∀ ω g, Shape 1 ρ L c ω → Test 1 x g →
    0 ≤ g → ∀ J, (∀ z, |J z| ≤ 1) → ∀ i, Tails F w a (profile F w ω) ω g J i
      (high K C ρ L c x) E α

def Dilute (F : Frame) (w : Window) (a m p K C A β : ℝ) :=
  ∀ ρ L c x, Range 1 ρ L c x m → ∀ ω g, Shape 1 ρ L c ω → Test 1 x g →
    0 ≤ g → ∀ t ∈ Icc (0:ℝ) 1,
      Distance.Bound F w
        (affine (profile F w ω) (Chart.tail L c x • g) t) ω c a
        (Chart.ceiling A ρ p) (light K C p ρ L) β

structure Ready (F : Frame) {B : ℝ} {G : Primitive.Control} (S : Shell F.ν B G) (w : Window)
    (M a q p D l m e A E X K C α β : ℝ) (n : ℕ) : Prop where
  optics : Optics.Constants F.ν A
  room : Chart.plain A+1 ≤ B
  base : 1 ≤ B
  large : B ≤ K
  start : 2000 ≤ K
  enough : exp 5 ≤ K
  shift : D*exp 2 ≤ K
  cost : 1 ≤ C
  range : 12*e ≤ 1
  small : p ≤ 1/32000
  loss : 4*p ≤ β/2
  holder : β ∈ Ioc (0:ℝ) (1/2)
  rate : 0 < α
  degree : 65 ≤ (n:ℝ)*(S.σ/2)
  epoch : 5 ≤ m
  packet : Packet F S w M a q p D l
  widths : Widths w G S.μ e m M
  drift : Drift F M a p D
  resources : ∀ U ≥ K, Resources S D (Chart.price A) X E (S.P.C^2) U
  exchange : F.NearExchange S M a w.v X p
  direct : Dilute F w a m p K C D β
  outer : Outer F w a m K C
  remote : Remote F w a m K C E α

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
