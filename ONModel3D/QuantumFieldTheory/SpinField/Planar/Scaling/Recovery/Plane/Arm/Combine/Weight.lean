module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Combine.Ratio
public import Mathlib.MeasureTheory.Function.L2Space

/-! The squared norm of a common combination is the measure weight
for the ratios. Multiplication by the combination preserves the weighted
norm, including for differences of approximants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm

open MeasureTheory
open scoped ENNReal ComplexConjugate

variable {I Ω : Type*} [Fintype I] [ambient : MeasurableSpace Ω]
variable {μ : Measure Ω} {e f : Ω → ℂ}

def squareWeight (μ : Measure Ω) (e : Ω → ℂ) : Measure Ω :=
  μ.withDensity fun x => ‖e x‖ₑ ^ (2 : ℕ)

theorem squareWeight_finite (he : MemLp e 2 μ) : IsFiniteMeasure (squareWeight μ e) := by
  have hi := (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mp he
  have hh := (hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg ‖e x‖)).mp
    hi.hasFiniteIntegral
  apply isFiniteMeasure_withDensity
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using hh.ne

theorem squareWeight_eLpNorm (he : Measurable e) (hf : Measurable f) :
    eLpNorm f 2 (squareWeight μ e) = eLpNorm (fun x => f x * e x) 2 μ := by
  have hfe : Measurable (fun x => f x * e x) := hf.mul he
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hfe.aestronglyMeasurable]
  have ht : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  simp only [ht,ENNReal.rpow_natCast]
  unfold squareWeight
  rw [lintegral_withDensity_eq_lintegral_mul _ (he.eNorm.pow_const _) (hf.eNorm.pow_const _)]
  simp only [Pi.mul_apply,eNorm_mul,mul_pow,mul_comm]

theorem squareWeight_memLp_iff (he : Measurable e) (hf : Measurable f) :
    MemLp f 2 (squareWeight μ e) ↔ MemLp (fun x => f x * e x) 2 μ := by
  rw [memLp_iff,memLp_iff,squareWeight_eLpNorm he hf]

theorem combine_ratio_memLp [IsFiniteMeasure μ]
    (g : I → Ω → ℂ) (hg : ∀ i, Measurable (g i)) (hg₂ : ∀ i, MemLp (g i) 2 μ)
    {m : MeasurableSpace Ω} (hm : m ≤ ambient)
    (L : I → I → Ω → ℂ) (hL : ∀ i j, Measurable[m] (L i j))
    (hcross : ∀ i j, L i j =ᵐ[μ] fun x => conj (g i x) * g j x) :
    ∃ (c : I → ℂ) (r : I → Ω → ℂ),
      IsFiniteMeasure (@squareWeight Ω ambient μ (combine c g)) ∧
      (∀ i, Measurable[m] (r i)) ∧
      (∀ i, MemLp (r i) 2 (@squareWeight Ω ambient μ (combine c g))) ∧
      ∀ i, g i =ᵐ[μ] fun x => r i x * combine c g x := by
  let _ : MeasurableSpace Ω := ambient
  obtain ⟨c,r,_,hr,_,heq⟩ := @combine_ratio I Ω _ ambient μ _ g hg m L hL hcross
  have hc : MemLp (combine c g) 2 μ := by
    exact memLp_finsetSum Finset.univ (f := fun i x => c i * g i x)
      fun i _ => (hg₂ i).const_smul (c i)
  have hcm : @Measurable Ω ℂ ambient _ (combine c g) := combine_measurable c hg
  refine ⟨c,r,squareWeight_finite hc,hr,fun i => ?_,heq⟩
  have hrm : @Measurable Ω ℂ ambient _ (r i) := (hr i).mono hm le_rfl
  exact (squareWeight_memLp_iff hcm hrm).mpr ((hg₂ i).ae_eq (heq i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm
end
