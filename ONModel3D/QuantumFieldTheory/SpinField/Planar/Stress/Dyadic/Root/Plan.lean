module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Array

/-! Sufficient estimates on the marked plan before averaging. The total
absolute size in a single realization controls the first moment without
a loss equal to the number of possible displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory


open Displacement

variable {Ξ : Type*} [MeasurableSpace Ξ] {π : Measure Ξ} [IsProbabilityMeasure π]
    {ν : Grid.Law} {r : ℕ} {H ρ : ℝ} {X : Ξ → Site → Observable}

def mass (r : ℕ) (X : Ξ → Site → Observable) (p : Ξ × SpinConfiguration 2) : ℝ :=
  ∑ u ∈ box r, |X p.1 u p.2|

def PlanBound.Invariant (π : Measure Ξ) (r : ℕ) (X : Ξ → Site → Observable) : Prop :=
  ∀ u ∈ box r, ∀ᵐ ξ ∂π, ∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2,
    ∀ σ τ : SpinConfiguration 2, (∀ x, (τ x).val = O (σ x).val) → X ξ u τ = X ξ u σ

/-- Hypotheses at the origin of the marked plan, before multiplying by
the intensity. A single measure-preserving map reflects all the labels. -/
structure PlanBound (π : Measure Ξ) (ν : Grid.Law) (r : ℕ) (X : Ξ → Site → Observable)
    (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  measurable : ∀ u ∈ box r, Measurable (fun p : Ξ × SpinConfiguration 2 => X p.1 u p.2)
  finite : ∀ u ∈ box r, ∀ σ, Integrable (fun ξ => X ξ u σ) π
  state : ∀ u ∈ box r, MemLp (fun p : Ξ × SpinConfiguration 2 => X p.1 u p.2) 2
    (π.prod ν.toMeasure)
  support : ∀ u ∈ box r, ∀ ξ, DependsOn (X ξ u) (box r : Set Site)
  centered : ∀ u ∈ box r, ∀ᵐ ξ ∂π, (∫ σ, X ξ u σ ∂ν.toMeasure) = 0
  reflect : ∃ θ : Ξ → Ξ, MeasurePreserving θ π π ∧ ∀ u ∈ box r, ∀ᵐ ξ ∂π, ∀ σ,
    X ξ (-u) (σ ∘ Neg.neg) = X (θ ξ) u σ
  free : Integrable (mass r X) (π.prod (freeCube r).toMeasure)
  mass_le : (∫ p, mass r X p ∂π.prod (freeCube r).toMeasure) ≤ H
  sixth : MemLp (mass r X) 6 (π.prod (freeCube (2*r)).toMeasure)
  sixth_le : lpNorm (mass r X) 6 (π.prod (freeCube (2*r)).toMeasure) ≤ H

omit [MeasurableSpace Ξ] in
theorem mass_nonneg (r : ℕ) (X : Ξ → Site → Observable) (p : Ξ × SpinConfiguration 2) :
    0 ≤ mass r X p := Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [IsProbabilityMeasure π] in
theorem PlanBound.integrable (h : PlanBound π ν r X H) {u : Site} (hu : u ∈ box r) :
    Integrable (fun p : Ξ × SpinConfiguration 2 => X p.1 u p.2) (π.prod (freeCube r).toMeasure) := by
  apply h.free.mono' (h.measurable u hu).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun v => |X p.1 v p.2|) (fun _ _ => abs_nonneg _) hu

theorem PlanBound.inBox (h : PlanBound π ν r X H) (ρ : ℝ) {u : Site} (hu : u ∈ box r) :
    InBox ν r (restore π ρ X u) :=
  ⟨(mean_measurable (μ := π) (h.measurable u hu)).const_smul ρ,
    (mean_memLp (h.measurable u hu) (h.state u hu)).const_smul ρ,
    fun _ _ he => congrArg (fun x => ρ • x) (mean_dependsOn (μ := π) (h.support u hu) he)⟩

theorem PlanBound.mean_zero (h : PlanBound π ν r X H) (ρ : ℝ) {u : Site} (hu : u ∈ box r) :
    (∫ σ, restore π ρ X u σ ∂ν.toMeasure) = 0 := by
  have hi := (h.state u hu).integrable (by norm_num)
  simp only [restore, Pi.smul_apply, smul_eq_mul, mean]
  rw [integral_const_mul, ← integral_prod_symm _ hi, integral_prod _ hi,
    integral_congr_ae (h.centered u hu), integral_zero, mul_zero]

omit [IsProbabilityMeasure π] in
theorem PlanBound.flip (h : PlanBound π ν r X H) (ρ : ℝ) {u : Site} (hu : u ∈ box r)
    (σ : SpinConfiguration 2) :
    restore π ρ X (-u) (σ ∘ Neg.neg) = restore π ρ X u σ := by
  obtain ⟨θ,hθ,he⟩ := h.reflect
  simp only [restore,Pi.smul_apply,mean]
  refine congrArg (fun x : ℝ => ρ • x) ?_
  have hi : Integrable (fun ξ => X ξ u σ) (π.map θ) := by
    rw [hθ.map_eq]
    exact h.finite u hu σ
  rw [integral_congr_ae ((he u hu).mono fun _ hξ => hξ σ),
    ← integral_map hθ.measurable.aemeasurable hi.aestronglyMeasurable, hθ.map_eq]

omit [IsProbabilityMeasure π] in
theorem PlanBound.integrable_restore [SFinite π] (h : PlanBound π ν r X H) (ρ : ℝ)
    {u : Site} (hu : u ∈ box r) : Integrable (restore π ρ X u) (freeCube r).toMeasure :=
  (h.integrable hu).integral_prod_right.smul ρ

omit [IsProbabilityMeasure π] in
theorem PlanBound.mass_restore [SFinite π] (h : PlanBound π ν r X H) (hρ : 0 ≤ ρ) :
    (∑ u ∈ box r, ∫ σ, |restore π ρ X u σ| ∂(freeCube r).toMeasure) ≤ ρ * H := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.mass_le hρ)
  unfold mass
  rw [integral_finsetSum _ (fun _ hu => (h.integrable hu).abs), Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [integral_prod_symm _ (h.integrable hu).abs, ← integral_const_mul]
  refine integral_mono (h.integrable_restore ρ hu).abs
    ((h.integrable hu).abs.integral_prod_right.const_mul ρ) ?_
  intro σ
  simp only [restore, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hρ, mean]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hρ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
