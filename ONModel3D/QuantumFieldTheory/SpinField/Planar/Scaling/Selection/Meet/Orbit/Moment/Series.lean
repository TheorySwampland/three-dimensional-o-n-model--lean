module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Bound
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every polynomially weighted L² layer bound on the regular core gives
all finite weighted moments by interpolation with the global high moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment

open Reference MeasureTheory Finset
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {p : ℕ} {f : Hilbert q}


theorem series (hk : K.push q = q) (f : LocalTest.regular hk) (m p : ℕ) (hp : 2 ≤ p) :
    Summable (fun j => weight m j *
      lpNorm ((source hk).slice cubes j f.val) p q.toMeasure) := by
  let k := (m+2)*p
  let M := 1 + ‖LocalTest.pack hk k ⟨f.val,f.property.1⟩‖
  let D := 1 + 2 * lpNorm f.val (↑(2*p : ℕ)) q.toMeasure
  have hM : 1 ≤ M := le_add_of_nonneg_right (norm_nonneg _)
  have hD : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg (by norm_num) lpNorm_nonneg)
  have hsum := ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide))).mul_left (M*D)
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (zero_le_one.trans (weight_one _ _)) lpNorm_nonneg) ?_ hsum
  intro j
  let g := (source hk).slice cubes j f.val
  have hnorm : weight k j * ‖g‖ ≤ M := by
    refine ((LocalTest.sum k ⟨f.val,f.property.1⟩).summable.le_tsum j
      (fun i _ => mul_nonneg (zero_le_one.trans (weight_one _ _)) (norm_nonneg _))).trans ?_
    rw [(LocalTest.sum k ⟨f.val,f.property.1⟩).tsum_eq]
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨hg,hu⟩ := slice_moment hk j (LocalTest.regular_moment f (2*p)) (by omega)
  have hl : lpNorm g p q.toMeasure ^ p ≤ ‖g‖ * D^(p-1) :=
    bound (norm_nonneg g) hp hg le_rfl (hu.trans (le_add_of_nonneg_left zero_le_one))
  rw [Nat.cast_add,Nat.cast_one,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (mul_nonneg
      (mul_nonneg (zero_le_one.trans (weight_one m j)) lpNorm_nonneg) (by positivity))
    (mul_nonneg (zero_le_one.trans hM) (zero_le_one.trans hD))
    (show p ≠ 0 by omega)).mp
  rw [mul_right_comm, weight, ← pow_add, mul_pow,← pow_mul]
  change weight k j * lpNorm g p q.toMeasure ^ p ≤ _
  calc
    _ ≤ weight k j * (‖g‖ * D^(p-1)) := mul_le_mul_of_nonneg_left hl
        (zero_le_one.trans (weight_one k j))
    _ ≤ M * D^(p-1) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ ≤ (M*D)^p := by
      rw [mul_pow]
      exact mul_le_mul (le_self_pow₀ hM (by omega)) (pow_le_pow_right₀ hD (by omega))
        (pow_nonneg (zero_le_one.trans hD) _) (pow_nonneg (zero_le_one.trans hM) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment
end
