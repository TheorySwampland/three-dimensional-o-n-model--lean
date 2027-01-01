module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Telescope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Convert the telescoped slope estimate into a seven-quarter remainder throughout the small-curvature interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

variable {f : ℝ → ℝ} {t u x E T R B K a : ℝ}

theorem Adjacent.remainder (h : Adjacent f T x (E*a)) (he : 0 ≤ E)
    (ha : 0 ≤ a) (ht : t ∈ Icc T x) :
    |f (exp (-t))-slope f x*exp (-t)| ≤ sumFactor*E*a*(exp (-t))^(7/4:ℝ) := by
  have hi := h.sum (mul_nonneg he ha) ht
  rw [show f (exp (-t))-slope f x*exp (-t) =
    (slope f t-slope f x)*exp (-t) by unfold slope; rw [sub_mul,div_mul_cancel₀ _ (exp_pos _).ne'],
    abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans_eq ?_
  rw [mul_assoc _ (fade t),fade,← exp_add,← exp_mul,mul_assoc sumFactor E]
  ring_nf

theorem Adjacent.estimate {s : ℝ} (h : Adjacent f T x (E*a)) (he : 0 ≤ E)
    (ha : 0 ≤ a) (hs : s ∈ Icc (exp (-x)) (exp (-T))) :
    |f s-slope f x*s| ≤ sumFactor*E*a*s^(7/4:ℝ) := by
  have hp := (exp_pos _).trans_le hs.1
  have ht : -log s ∈ Icc T x :=
    ⟨by linarith only [(log_le_iff_le_exp hp).mpr hs.2],
     by linarith only [(le_log_iff_exp_le hp).mpr hs.1]⟩
  simpa only [neg_neg,exp_log hp] using h.remainder he ha ht

def ceiling (T E B : ℝ) := 2*B/exp (-T) + sumFactor*E

theorem Adjacent.ceiling (h : Adjacent f T x (E*a)) (he : 0 ≤ E) (ha : 0 ≤ a)
    (hT : 0 ≤ T) (hx : T ≤ x) (hb : 0 ≤ B)
    (hf : |f (exp (-T))| ≤ B*a*(1+exp (-T))) :
    |slope f x| ≤ Delay.ceiling T E B*a := by
  refine h.bound he ha hT hx (B := 2*B/exp (-T)) ?_
  rw [slope,abs_div,abs_of_pos (exp_pos _),div_mul_eq_mul_div,div_le_div_iff_of_pos_right
    (exp_pos _)]
  have hi : 1+exp (-T) ≤ 2 := by linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr hT)]
  exact hf.trans ((mul_le_mul_of_nonneg_left hi (mul_nonneg hb ha)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
