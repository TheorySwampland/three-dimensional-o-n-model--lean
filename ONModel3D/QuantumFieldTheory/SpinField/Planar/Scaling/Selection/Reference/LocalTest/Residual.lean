module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Regular
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Characterize spatial regularity by approximation in finite boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

def error (hk : K.push q = q) (n : ℕ) (f : Hilbert q) :=
  f - (source hk).localize (cubes.box n) f

/-- Every polynomially weighted norm controls the residual in the actual letter law. -/
theorem error_weight (f : rapid hk) (m n : ℕ) :
    stageWeight m n * ‖error hk n f.val‖ ≤ ‖pack hk m f‖ := by
  let g := error hk n f.val
  have ht : Tendsto (fun j => (source hk).localize (cubes.box j) g) atTop (𝓝 g) := by
    have hh : (source hk).localize (cubes.box n) f.val ∈ core hk := by
      rw [Sample.localize_apply]
      exact expand_mem hk _ _
    unfold g error
    simp only [map_sub]
    exact f.property.1.sub (converge hk hh)
  refine le_of_tendsto (ht.norm.const_mul (stageWeight m n)) (Eventually.of_forall fun j => ?_)
  have hb := (sum m f).summable.sum_le_tsum (range (j+1)) (fun k _ =>
    mul_nonneg (zero_le_one.trans (weight_one _ _)) (norm_nonneg _))
  rw [← Sample.sum_slice]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (zero_le_one.trans
    (weight_one _ _))).trans (le_trans ?_ (hb.trans_eq (sum m f).tsum_eq))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [show g = f.val - (source hk).localize (cubes.box n) f.val from rfl, Sample.slice_residual]
  split
  · rw [norm_zero,mul_zero]
    exact mul_nonneg (zero_le_one.trans (weight_one _ _)) (norm_nonneg _)
  rename_i h
  change _ ≤ stageWeight m k * ‖(source hk).slice cubes k f.val‖
  unfold stageWeight
  gcongr
  omega

theorem rapid_of_error (hk : K.push q = q) (f : Hilbert q)
    (h : ∀ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, stageWeight m n * ‖error hk n f‖ ≤ C) :
    f ∈ rapid hk := by
  obtain ⟨C,hC,hc⟩ := h 1
  apply of_summable
  · refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) ((tendsto_const_nhds (x := C)).div_atTop
        (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)))
    rw [dist_comm,dist_eq_norm,le_div_iff₀' (by positivity)]
    simpa only [Meet.Reading.Orbit.weight,pow_one,error] using hc n
  intro m
  obtain ⟨D,hD,hd⟩ := h (m+2)
  have hs := ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))).mul_left (2^m * D)
  rw [← summable_nat_add_iff 1]
  refine hs.of_norm_bounded fun n => ?_
  rw [Sample.amount,Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (weight_one _ _))
    (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (slice_bound hk n f)
    (zero_le_one.trans (weight_one _ _))).trans ?_
  rw [stageWeight,Nat.cast_add,Nat.cast_one,mul_one_div,le_div_iff₀ (by positivity)]
  have hu : (n:ℝ)+1+1 ≤ 2*((n:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hu m) (norm_nonneg _)) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hd n) (by positivity))
  rw [stageWeight,pow_add,mul_pow]
  unfold error
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
