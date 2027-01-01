module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Screen.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Extra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the common power first, then combine the central radius
gain with screening of the distant test in one angular readout. -/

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

variable {Q : ℕ}

def power (P Q : ℕ) := max P (max Q 37)

def rate (H V : ℝ) (S : Shell ν B G) :=
  H+2*Inward.amount S+V

theorem extra (he : Conversion A Y) (hH : 1 ≤ H) (hV : 1 ≤ V)
    (hh : Central S.η H n Q) (hF : F.ν = ν)
    (hN : 2*(N:ℝ) ≤ M) (hO : Shelter.Visit ν S₀ p₀ O F w.f)
    (ht : Shelter.Target ν S₀ p₀ O (Chart.floor A) Z k N)
    (hd : Inward.Screen.Target S.η α n P j k Z V)
    (h : Ready F S w M a q p D l m e A E X K C α β n) :
    Extra F w a m K C S.η (Y*rate H V S) (power P Q) j := by
  intro ρ L c x u ω g s hg J hj i U v
  have hu : 1 ≤ U := unit h u
  have ha := Inward.amount_pos S
  have h₁ := zero_lt_one.trans_le hH
  have h₂ := zero_lt_one.trans_le hV
  have hv : 0 < rate H V S := by unfold rate; positivity
  have hr := zero_lt_one.trans_le hu
  constructor
  · intro R hR hJ
    have hp := hr.trans_le hR
    have hc := short h u s hh hH ((le_max_left ..).trans (le_max_right ..) : Q ≤ power P Q)
      ((le_max_right ..).trans (le_max_right ..)) hj hR hJ i
    have hm : 0 ≤ rate H V S*U^(power P Q)*R^(-S.η/2) := by positivity
    exact (he h u s hg hm (hc.mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂.le)
        (pow_nonneg hr.le _)) (rpow_nonneg hp.le _)))).trans_eq (by ring)
  intro hρ hc hx
  subst ρ
  have hp : 0 < min (depth x) L := by linarith only [hx]
  have hs := distant h u s hF hN hO ht hd hc hx hj i
  have hm : 0 ≤ rate H V S*U^(power P Q)/(min (depth x) L)^j := by positivity
  have hb : V ≤ rate H V S := le_add_of_nonneg_left (by positivity)
  exact (he h u s hg hm (hs.mono (div_le_div_of_nonneg_right
    (mul_le_mul hb (pow_le_pow_right₀ hu (le_max_left ..)) (by positivity) hv.le)
    (by positivity)))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.UnitPrice.Screen
end
