module

public import ONModel3D.Definition.Ising
public import ONModel3D.StatisticalMechanics.Reduction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Boolean encoding of one-component patterns and laws. The common product
mass cancels in every finite expectation, including the empty pattern. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Ising

open Filter MeasureTheory
open QFTModel.ONModel3D.Ising (spinEquiv spinEquiv_apply coordinate inner_eq_mul mass)
open scoped Topology InnerProductSpace

variable {Λ : Finset Site}

def patternEquiv (Λ : Finset Site) : (↥Λ → Bool) ≃ Pattern 1 Λ :=
  Equiv.piCongrRight fun _ => spinEquiv

def configEquiv : (Site → Bool) ≃ SpinConfiguration 1 :=
  Equiv.piCongrRight fun _ => spinEquiv

theorem continuous_encode : Continuous configEquiv :=
  continuous_pi fun i => (continuous_of_discreteTopology (f := spinEquiv)).comp
    (continuous_apply i)

theorem continuous_decode : Continuous configEquiv.symm := by
  have : Finite (Spin 1) := Finite.of_equiv Bool spinEquiv
  exact continuous_pi fun i => (continuous_of_discreteTopology (f := spinEquiv.symm)).comp
    (continuous_apply i)

theorem continuous_decode_pattern (Λ : Finset Site) : Continuous (patternEquiv Λ).symm := by
  have : Finite (Spin 1) := Finite.of_equiv Bool spinEquiv
  exact continuous_pi fun i => (continuous_of_discreteTopology (f := spinEquiv.symm)).comp
    (continuous_apply i)

theorem coordinate_decode (σ : SpinConfiguration 1) (x : Site) :
    (if configEquiv.symm σ x then (1 : ℝ) else -1) = (σ x).val 0 := by
  change (if spinEquiv.symm (σ x) then (1 : ℝ) else -1) = _
  rw [← spinEquiv_apply, Equiv.apply_symm_apply]

theorem abs_coordinate (x : Spin 1) : |x.val 0| = 1 := by
  rcases coordinate x with h | h <;> simp [h]

theorem norm_coordinate (v : SpinSpace 1) : ‖v‖ = |v 0| := by
  have h : ‖v‖ ^ 2 = |v 0| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change (∑ i : Fin 1, v i * star (v i)) = _
    rw [Fin.sum_univ_one, star_trivial, sq_abs, pow_two]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp h

/-- Coordinatewise relabeling is a bijection on probability laws. -/
def lawEquiv : ProbabilityMeasure (SpinConfiguration 1) ≃ ProbabilityMeasure (Site → Bool) where
  toFun ν := ν.map configEquiv.symm
  invFun ν := ν.map configEquiv
  left_inv ν := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,
      Measure.map_map continuous_encode.measurable continuous_decode.measurable,
      Equiv.self_comp_symm, Measure.map_id]
  right_inv ν := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,
      Measure.map_map continuous_decode.measurable continuous_encode.measurable,
      Equiv.symm_comp_self, Measure.map_id]

theorem integral_lawEquiv (ν : ProbabilityMeasure (SpinConfiguration 1))
    {F : (Site → Bool) → ℝ} (hf : Continuous F) :
    (∫ σ, F σ ∂(lawEquiv ν).toMeasure) = ∫ σ, F (configEquiv.symm σ) ∂ν.toMeasure :=
  integral_map continuous_decode.measurable.aemeasurable hf.aestronglyMeasurable

theorem mass_pattern (η : ↥Λ → Bool) :
    (reference 1 Λ).real {patternEquiv Λ η} = (1 / 2 : ℝ) ^ Λ.card := by
  rw [measureReal_def, reference, Measure.pi_singleton, ENNReal.toReal_prod]
  have hm (i : ↥Λ) : (sphereLaw 1 {patternEquiv Λ η i}).toReal = 1 / 2 := mass (η i)
  simp only [hm, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

theorem integral_reference_one (F : Pattern 1 Λ → ℝ) :
    (∫ η, F η ∂reference 1 Λ) = (1 / 2 : ℝ) ^ Λ.card * ∑ η, F (patternEquiv Λ η) := by
  let := Fintype.ofEquiv (↥Λ → Bool) (patternEquiv Λ)
  rw [integral_fintype (Integrable.of_finite (μ := reference 1 Λ) (f := F)),
    ← (patternEquiv Λ).sum_comp (fun η => (reference 1 Λ).real {η} • F η)]
  simp only [mass_pattern, smul_eq_mul, Finset.mul_sum]

theorem finiteExpectation_one (β : ℝ) (Λ : Finset Site) (b : Site → SpinSpace 1)
    (F : Pattern 1 Λ → ℝ) :
    finiteExpectation β Λ b F =
      (∑ η, F (patternEquiv Λ η) * weight β Λ b (patternEquiv Λ η)) /
        ∑ η, weight β Λ b (patternEquiv Λ η) := by
  unfold finiteExpectation
  dsimp only
  rw [integral_reference_one, integral_reference_one, mul_div_mul_left _ _ (by positivity)]

end QFTModel.ONModel3D.StatisticalMechanics.Ising
end
