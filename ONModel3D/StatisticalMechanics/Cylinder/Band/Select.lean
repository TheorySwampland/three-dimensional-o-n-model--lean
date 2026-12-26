module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Parts
import Mathlib.Tactic

/-! Selecting one term of a product expansion costs at most the
product of the sums of absolute coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory Finset

variable {X I : Type*} [Fintype I] [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] {J : I → Type*}
    [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]

theorem select (μ : Measure X) [IsFiniteMeasure μ]
    (c : ∀ i, J i → ℝ) (f : ∀ i, J i → X → ℝ) (hc : ∀ i j, Continuous (f i j)) :
    ∃ u : ∀ i, J i,
      |∫ σ, ∏ i, ∑ j, c i j * f i j σ ∂μ| ≤
        (∏ i, ∑ j, |c i j|) * |∫ σ, ∏ i, f i (u i) σ ∂μ| := by
  classical
  obtain ⟨u,_,hu⟩ := exists_max_image (univ : Finset (∀ i, J i))
    (fun v => |∫ σ, ∏ i, f i (v i) σ ∂μ|) univ_nonempty
  refine ⟨u,?_⟩
  have hi (v : ∀ i, J i) :
      Integrable (fun σ => (∏ i, c i (v i)) * ∏ i, f i (v i) σ) μ :=
    (continuous_const.mul (continuous_finsetProd _ fun i _ => hc i (v i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have expand (σ : X) := Fintype.prod_sum (fun i j => c i j * f i j σ)
  simp_rw [expand,prod_mul_distrib]
  rw [integral_finsetSum _ (fun v _ => hi v),Fintype.prod_sum (fun i j => |c i j|),sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  rw [integral_const_mul,abs_mul,Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (hu v hv) (prod_nonneg fun _ _ => abs_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
