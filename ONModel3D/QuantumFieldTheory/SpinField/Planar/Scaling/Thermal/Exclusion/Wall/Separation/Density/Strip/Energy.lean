module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! Elementary estimates for even moments on a single measure
space. Finiteness includes the zeroth moment, hence the total mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

def energy (μ : Measure Ω) (X : Ω → ℝ) (n : ℕ) := ∫ σ, X σ ^ (2*n) ∂μ

structure All (μ : Measure Ω) (X : Ω → ℝ) : Prop where
  measurable : Measurable X
  power : ∀ n : ℕ, Integrable (fun σ => X σ ^ (2*n)) μ

theorem even (n : ℕ) : Even (2*n) := ⟨n,two_mul _⟩

theorem energy_nonneg (μ : Measure Ω) (X : Ω → ℝ) (n : ℕ) : 0 ≤ energy μ X n :=
  integral_nonneg fun _ => (even n).pow_nonneg _

theorem All.sum (hx : All μ X) (hy : All μ Y) (n : ℕ) :
    Integrable (fun σ => (2:ℝ)^(2*n-1) * (X σ^(2*n) + Y σ^(2*n))) μ :=
  ((hx.power n).add (hy.power n)).const_mul _

theorem All.add (hx : All μ X) (hy : All μ Y) : All μ (X+Y) := by
  refine ⟨hx.measurable.add hy.measurable, fun n =>
    (hx.sum hy n).mono' ((hx.measurable.add hy.measurable).pow_const _).aestronglyMeasurable
      (.of_forall fun σ => ?_)⟩
  rw [Real.norm_eq_abs,abs_of_nonneg ((even n).pow_nonneg _)]
  exact (even n).add_pow_le

theorem energy_add (hx : All μ X) (hy : All μ Y) (n : ℕ) :
    energy μ (X+Y) n ≤ 2^(2*n-1) * (energy μ X n + energy μ Y n) := by
  unfold energy
  rw [← integral_add (hx.power n) (hy.power n),← integral_const_mul]
  exact integral_mono ((hx.add hy).power n) (hx.sum hy n) fun _ => (even n).add_pow_le

theorem All.neg (hx : All μ X) : All μ (-X) := by
  refine ⟨hx.measurable.neg,fun n => ?_⟩
  simpa only [Pi.neg_apply,(even n).neg_pow] using hx.power n

theorem energy_neg (μ : Measure Ω) (X : Ω → ℝ) (n : ℕ) :
    energy μ (-X) n = energy μ X n := by
  simp only [energy,Pi.neg_apply,(even n).neg_pow]

theorem All.squared (hx : All μ X) (n : ℕ) :
    Integrable (fun σ => (X σ^n)^2) μ := by
  simpa only [← pow_mul,mul_comm n 2] using hx.power n

theorem All.mul (hx : All μ X) (hy : All μ Y) : All μ (X*Y) := by
  refine ⟨hx.measurable.mul hy.measurable,fun n => ?_⟩
  have hf := (memLp_two_iff_integrable_sq
    (hx.measurable.pow_const (2*n)).aestronglyMeasurable).mpr (hx.squared _)
  have hg := (memLp_two_iff_integrable_sq
    (hy.measurable.pow_const (2*n)).aestronglyMeasurable).mpr (hy.squared _)
  simp only [Pi.mul_apply,mul_pow]
  exact hf.integrable_mul hg

theorem energy_mul (hx : All μ X) (hy : All μ Y) (n : ℕ) :
    energy μ (X*Y) n ≤ Real.sqrt (energy μ X (2*n)) * Real.sqrt (energy μ Y (2*n)) := by
  have he := OrderedPhase.Wick.abs_integral_mul_le_sqrt (hx.squared (2*n)) (hy.squared (2*n))
  simpa only [energy,Pi.mul_apply,mul_pow,← pow_mul,mul_comm (2*n) 2] using
    (le_abs_self _).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
