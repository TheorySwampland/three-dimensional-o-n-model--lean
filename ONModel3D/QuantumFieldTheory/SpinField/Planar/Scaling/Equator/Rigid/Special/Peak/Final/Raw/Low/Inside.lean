module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Plateau
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Open
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The auxiliary moving window is identically one on all
intermediate annuli. On the very small annuli we retain its
original uniform derivative bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}

open Equator.Quiet.Profile.Insertion (cut)
def deep (d : Data) := 1000 ≤ d.n ∧ exp (-(d.n/8)) ≤ d.s

theorem lower (hd : deep d) (_hs : 0 < d.s) :
    1-log (d.s^3) ≤ d.n := by
  have he := log_le_log (exp_pos _) hd.2
  rw [log_exp] at he
  rw [log_pow]
  norm_num
  linarith only [hd.1,he]

theorem plateau (hd : deep d) (hs : 0 < d.s) (hx : 10*d.s ≤ ‖x‖)
    (hq : Q d.s x ≤ 1) : Angular.window d.s d.n x = 1 := by
  have hd' := D_pos hs.le x
  have hh : d.s^3 ≤ Q d.s x/D d.s x := by
    rw [le_div_iff₀ hd']
    have ha : 4*(10*d.s)^2 ≤ 16*Source.quadratic x := by
      linarith only [pow_le_pow_left₀ (by positivity) hx 2,Source.Lattice.quadratic_lower x]
    have hb : D d.s x ≤ 2 := by unfold Source.Motion.D; linarith only [hq]
    rw [Q]
    linarith only [mul_le_mul_of_nonneg_left ha hs.le,
      mul_le_mul_of_nonneg_left hb (pow_pos hs 3).le,pow_pos hs 3]
  have he : 1/2 ≤ (D d.s x)⁻¹ := by
    rw [← one_div (D d.s x),div_le_div_iff₀ (by norm_num) hd',Source.Motion.D]
    linarith only [hq]
  have hf : 1-log (1/2) ≤ d.n := by
    rw [one_div,log_inv]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),hd.1]
  rw [Angular.window,Angular.window_eq hs,Data.gate_above (pow_pos hs _) hh (lower hd hs),
    Data.gate_above (by norm_num : (0:ℝ)<1/2) he hf,one_mul]

namespace Box
variable (b : Box d u R ℓ x)
include b

theorem sector_eq (hd : deep d) (hr : 10^6*d.s ≤ R) :
    Angular.sector d.s d.n R = Angular.shell R := by
  funext y
  unfold Angular.sector
  by_cases hy : Angular.shell R y = 0
  · rw [hy,mul_zero]
  have he := Angular.shell_location b.positive hy
  have hv : 10*d.s ≤ ‖y‖ := by linarith only [hr,he.1,b.curvature_pos]
  have hw : ‖y‖ ≤ ℓ := by linarith only [he.2,b.small,b.large]
  have hq : Q d.s y ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((quadratic_norm _).trans
      (pow_le_pow_left₀ (norm_nonneg _) hw 2)) b.curvature_pos.le).trans
        (b.curvature_small.trans (by norm_num))
  rw [plateau hd b.curvature_pos hv hq,one_mul]

end Box

def window (d : Data) (R : ℝ) (y : Point 2) := Angular.sector d.s d.n R y / d.s

theorem clear (e : d.Valid) (u R : ℝ) (x : Point 2) : (tile d u R x).Clear (window d R) := by
  intro v hv h
  exact Data.clear e (tile d u R x) rfl rfl R _ hv (fun hh => h (by rw [window,hh,zero_div]))

theorem plain_window (e : Unmasked d) (hu : u ∈ Icc (0:ℝ) 1) (R : ℝ) (x : Point 2) :
    Plain (tile d u R x) d.F d.w d.ε (window d R) := by
  intro v hv z hz
  refine e _ hu _ ?_ _ hz
  intro hh
  exact hv (by rw [window,Angular.sector,hh,zero_mul,zero_div])

theorem portion (d : Data) (u R : ℝ) (x v : Point 2) :
    (tile d u R x).portion d.F d.w d.ε (window d R) v =
      cut (1/32) v * (d.slice R u (x+side R • v)/d.s) := by
  rw [Data.slice_eq]
  change cut (1/32) v * reading d.F d.w d.t d.s u d.ε d.h (window d R) (x+side R • v) = _
  unfold reading window
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
