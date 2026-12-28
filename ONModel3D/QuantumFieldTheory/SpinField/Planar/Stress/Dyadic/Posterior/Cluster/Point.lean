module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Cumulant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Law

/-! Pointwise comparison between two different observation tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory

namespace Cluster

open StatisticalMechanics.FixedCenter.Five

theorem cumulant_map {E H : Type} [MeasurableSpace E] [MeasurableSpace H]
    {P : Measure E} {g : E → H} (hg : Measurable g)
    {n : ℕ} {F : Fin n → H → ℝ} (hf : ∀ k, Measurable (F k)) :
    cumulant (P.map g) n F = cumulant P n (fun k => F k ∘ g) := by
  have h₁ (k : Fin n) : (∫ x, F k x ∂P.map g) = ∫ x, F k (g x) ∂P :=
    integral_map hg.aemeasurable (hf k).aestronglyMeasurable
  have h₂ (k l : Fin n) : (∫ x, F k x * F l x ∂P.map g) = ∫ x, F k (g x) * F l (g x) ∂P :=
    integral_map hg.aemeasurable ((hf k).mul (hf l)).aestronglyMeasurable
  have h₃ (k l m : Fin n) : (∫ x, F k x * F l x * F m x ∂P.map g) =
      ∫ x, F k (g x) * F l (g x) * F m (g x) ∂P :=
    integral_map hg.aemeasurable (((hf k).mul (hf l)).mul (hf m)).aestronglyMeasurable
  rcases n with _ | (_ | (_ | (_ | n)))
  · rfl
  · rfl
  · simp only [cumulant, Pi.mul_apply, h₁, h₂, Function.comp_apply]
  · simp only [cumulant, Pi.mul_apply, h₁, h₂, h₃, Function.comp_apply]
  · rfl

variable {I J Ω Ω' : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ν : ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω'}
    {S : I × Fin 2 → Ω → ℝ} {V : I → Axis → Fin 2 → Ω → ℝ}
    {T : J × Fin 2 → Ω' → ℝ} {W : J → Axis → Fin 2 → Ω' → ℝ}
    {n : ℕ} {c B R : ℝ}

theorem mixed_eq_cumulant (ν : ProbabilityMeasure Ω)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j))
    (y : I × Fin 2 → ℝ) (i : Fin n → I) (b : Fin n → Axis) :
    mixed ν S V y n i b = cumulant (joint ν S V y i b) n (value y i) := by
  rw [joint, image, cumulant_map (measurable_tuple hS hV i b) (measurable_value y i)]
  rcases n with _ | (_ | (_ | (_ | n)))
  · rfl
  · rfl
  · simp only [mixed, posterior_eq_integral ν hS]
    rfl
  · simp only [mixed, posterior_eq_integral ν hS]
    rfl
  · rfl

/-- The reports can have different prior spaces, dimensions and labels.
Only the observations at the selected positions must coincide. -/
theorem mixed_gap (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ k a j, Controlled ν c B (V k a j))
    (hT : ∀ u, Controlled μ c B (T u)) (hW : ∀ k a j, Controlled μ c B (W k a j))
    {y : I × Fin 2 → ℝ} {z : J × Fin 2 → ℝ} (hy : size y ≤ R) (hz : size z ≤ R)
    {i : Fin n → I} {j : Fin n → J} (b : Fin n → Axis) (b' : Fin n → Axis)
    (he : ∀ k a, y (i k,a) = z (j k,a)) :
    |mixed ν S V y n i b - mixed μ T W z n j b'| ≤ cost c B * R ^ 3 *
      Real.sqrt (tvDist (joint ν S V y i b) (joint μ T W z j b')) := by
  have hs := fun u => (hS u).measurable
  have hv := fun k a t => (hV k a t).measurable
  have ht := fun u => (hT u).measurable
  have hw := fun k a t => (hW k a t).measurable
  have hp := joint_probability ν hs hv y i b
  have hq := joint_probability μ ht hw z j b'
  have hf : value y i = value z j := by
    funext k x
    simp only [value, he]
  have hu := joint_envelope hc hB hS hV hy i b
  rw [hf] at hu
  rw [mixed_eq_cumulant ν hs hv, mixed_eq_cumulant μ ht hw, hf]
  exact cumulant_gap hc hB ((one_le_size y).trans hy) hu (joint_envelope hc hB hT hW hz j b')

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
