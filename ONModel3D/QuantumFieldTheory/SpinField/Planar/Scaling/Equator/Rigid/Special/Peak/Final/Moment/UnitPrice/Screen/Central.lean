module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Screen.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The inner exchange and the magnetic endpoint have a common
radius gain. Its order is independent of the compactness constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.UnitPrice.Screen

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (driveTest)
open Moment.Trial (Tails Envelope schedule)
open Moment.Guard (Scope)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c y : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n j P k : ℕ}
variable {S₀ : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S₀} {hp : p₀ ≠ 0}
    {O : Set (FieldLaw 2)} {Z W η : ℝ} {N : ℕ}

variable (h : Ready F S w M a q p D l m e A E X K C α β n)
    (u : Range 1 ρ L c x m) (s : Shape 1 ρ L c ω)

def Central (η A : ℝ) (n P : ℕ) :=
  ∀ {F : Frame} {B : ℝ} {G : Primitive.Control} {Y : Shell F.ν B G}
    {w : Window} {M a q p C l H U D E K R : ℝ} {f g ω : Point 2 → ℝ}
    {c : Point 2} {J : Site → ℝ},
    Y.η = η → 65 ≤ (n:ℝ)*(Y.σ/2) →
    ∀ h : Scope F Y w M a q p C l H U D E K f g ω,
    IsBoundedObservable F.A → CompactSource g →
    (∀ X ≥ U, Envelope F (schedule Y (zero_le_one.trans h.amp) h.pos (C*X^12) (F.mass f)) f g K) →
    Suitable F 1 c J → U ≤ R → Inward.Short F J R → ∀ i,
      |derivative F w a f ω J i g| ≤ A*U^P*R^(-η/2)

theorem central (hη : 0 < η) (n : ℕ) :
    ∃ A ≥ (1:ℝ), ∃ P : ℕ, Central η A n P := Inward.derivative hη n

variable {Q : ℕ}

include h u s in
theorem short (hh : Central S.η H n Q) (hH : 1 ≤ H)
    (hP : Q ≤ P) (hQ : 37 ≤ P)
    (hj : Suitable F 1 c J) (hr : high K C ρ L c x ≤ R)
    (hs : Inward.Short F J R) (i : Fin 3) :
    Charge F w a ω x J i ((H+2*Inward.amount S)*(high K C ρ L c x)^P*R^(-S.η/2)) := by
  let U := high K C ρ L c x
  have hu : 1 ≤ U := unit h u
  have ht := zero_lt_one.trans_le hu
  have hv := ht.trans_le hr
  have ha := Inward.amount_pos S
  have hp := zero_lt_one.trans_le hH
  constructor
  · intro g hg hn hb
    have hd := hh (Y := S) rfl h.degree (h.large_scope u s hg hn) h.bounded hg.compact
      (h.shifted u s hg hn hb) hj hr hs i
    exact hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right (by positivity)) (pow_le_pow_right₀ hu hP)
        (by positivity) (by positivity)) (by positivity))
  intro b hb
  have hd := Inward.endpoint (h.large_scope u s hb.part.1 hb.part.2) hr hs
    (fun y _ => hb.bounded y)
    (fun y hy => drift h u s (hy.trans (depth_one x))) (bound hj) i
  have he := rpow_le_rpow_of_exponent_le (hu.trans hr)
    (by linarith only [S.small.1] : -S.η ≤ -S.η/2)
  exact hd.trans (mul_le_mul
    (mul_le_mul (le_add_of_nonneg_left hp.le) (pow_le_pow_right₀ hu hQ)
      (by positivity) (by positivity)) he (by positivity) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.UnitPrice.Screen
end
