module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Reading
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the three-dimensional lattice each geometric shell has bounded inverse-cube mass. Summation to an exponential cutoff costs only a linear factor in the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt

open Critical Finset Real
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

def weight (v : Site) := ((max ‖v‖ 1)^3)⁻¹

theorem weight_nonneg (v : Site) : 0 ≤ weight v := by
  unfold weight
  positivity

theorem shell (m : ℕ) :
    ∑ v ∈ box (3^(m+1)) \ box (3^m), weight v ≤ 343 := by
  have hq := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := m)
  have hp := zero_lt_one.trans_le hq
  refine (sum_le_sum (g := fun _ => (((3:ℝ)^m)^3)⁻¹) ?_).trans ?_
  · intro v hv
    have hh : (3:ℝ)^m ≤ ‖v‖ := by
      have he := lt_of_not_ge (mt mem_box_norm.mpr (mem_sdiff.mp hv).2)
      exact_mod_cast he.le
    exact inv_anti₀ (pow_pos hp 3) (pow_le_pow_left₀ hp.le (hh.trans (le_max_left ..)) 3)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
    (inv_nonneg.mpr (pow_nonneg hp.le 3))).trans ?_
  rw [box_card,← div_eq_mul_inv,div_le_iff₀ (pow_pos hp 3)]
  push_cast
  refine (pow_le_pow_left₀ (by positivity)
    (show 2*(3:ℝ)^(m+1)+1 ≤ 7*3^m by rw [pow_succ]; linarith only [hq]) 3).trans_eq ?_
  ring

theorem layers (m : ℕ) :
    ∑ v ∈ box (3^m), weight v ≤ 343*((m:ℝ)+1) := by
  induction m with
  | zero =>
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun v _ =>
      inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_right ‖v‖ 1))).trans ?_
    rw [sum_const,nsmul_eq_mul,box_card]
    norm_num
  | succ m ih =>
    have hh := shell m
    rw [sum_sdiff_eq_sub (Critical.Cut.box_subset
      (Nat.pow_le_pow_right (by decide : 0 < 3) m.le_succ))] at hh
    rw [Nat.cast_succ]
    linarith only [hh,ih]

variable {n j L : ℕ} {S : Finset Site}

theorem count (hn : (n:ℝ) ≤ exp (L*(j:ℝ))) (hS : S ⊆ box n) :
    ∑ v ∈ S, weight v ≤ 343*((L:ℝ)*j+1) := by
  have hu : n ≤ 3^(L*j) := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow,Nat.cast_ofNat]
    refine hn.trans ?_
    rw [← Nat.cast_mul,← mul_one ((L*j:ℕ):ℝ),exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
  refine (sum_le_sum_of_subset_of_nonneg (hS.trans (Critical.Cut.box_subset hu))
    (fun v _ _ => weight_nonneg v)).trans ?_
  simpa only [Nat.cast_mul] using layers (L*j)

theorem cells (hn : (n:ℝ) ≤ exp (L*(j:ℝ))) (hS : S ⊆ box n) :
    (S.card:ℝ) ≤ 27*exp (3*(L*(j:ℝ))) := by
  refine (Nat.cast_le.mpr (card_le_card hS)).trans ?_
  rw [box_card]
  push_cast
  have he := one_le_exp (by positivity : 0 ≤ L*(j:ℝ))
  refine (pow_le_pow_left₀ (by positivity)
    (show 2*(n:ℝ)+1 ≤ 3*exp (L*(j:ℝ)) by linarith only [he,hn]) 3).trans_eq ?_
  rw [mul_pow,← exp_natCast_mul]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt
end
