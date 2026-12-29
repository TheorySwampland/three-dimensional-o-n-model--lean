module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Riesz

/-! The probe Gram matrix and the mixed readings determine the norm
of a vector in the closed probe span. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Set
open scoped InnerProductSpace

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {v : ι → E} {w : ι → F} {x : E} {y : F}

private theorem bounded_of_gram (hg : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    Bounded v (fun i => ⟪y, w i⟫_ℂ) ‖y‖ := by
  intro c
  let z := Finsupp.linearCombination ℂ v c
  let u := Finsupp.linearCombination ℂ w c
  have hp : ⟪z, z⟫_ℂ = ⟪u, u⟫_ℂ := by
    simp only [z, u, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum]
    simp only [inner_smul_left, inner_smul_right, hg]
  have hn : ‖z‖ = ‖u‖ := by
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), hp]
  have he : Finsupp.linearCombination ℂ (fun i => ⟪y, w i⟫_ℂ) c = ⟪y, u⟫_ℂ := by
    simp only [u, Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, inner_smul_right,
      smul_eq_mul]
  rw [he]
  change ‖⟪y, u⟫_ℂ‖ ≤ ‖y‖ * ‖z‖
  rw [hn]
  exact norm_inner_le_norm _ _

variable [CompleteSpace E] [CompleteSpace F]

theorem norm_eq_of_gram
    (hx : x ∈ (Submodule.span ℂ (range v)).topologicalClosure)
    (hy : y ∈ (Submodule.span ℂ (range w)).topologicalClosure)
    (hg : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ)
    (he : ∀ i, ⟪x, v i⟫_ℂ = ⟪y, w i⟫_ℂ) : ‖x‖ = ‖y‖ := by
  exact le_antisymm ((bounded_of_gram hg).le (norm_nonneg y) hx he)
    ((bounded_of_gram fun i j => (hg i j).symm).le (norm_nonneg x) hy fun i => (he i).symm)

theorem norm_eq_on_relabel {σ : ι → ι} {a : ι → ℝ} (hσ : Function.Surjective σ)
    (ha : ∀ i, 0 < a i)
    (hx : x ∈ (Submodule.span ℂ (range v)).topologicalClosure)
    (hy : y ∈ (Submodule.span ℂ (range w)).topologicalClosure)
    (hg : ∀ i j, ⟪v i, v j⟫_ℂ =
      ⟪(a i : ℂ) • w (σ i), (a j : ℂ) • w (σ j)⟫_ℂ)
    (he : ∀ i, ⟪x, v i⟫_ℂ = ⟪y, (a i : ℂ) • w (σ i)⟫_ℂ) : ‖x‖ = ‖y‖ := by
  let u (i : ι) := (a i : ℂ) • w (σ i)
  have hs : Submodule.span ℂ (range w) ≤ Submodule.span ℂ (range u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := hσ j
    have hi : u i ∈ Submodule.span ℂ (range u) := Submodule.subset_span ⟨i, rfl⟩
    have h := (Submodule.span ℂ (range u)).smul_mem (a i : ℂ)⁻¹ hi
    change w (σ i) ∈ Submodule.span ℂ (range u)
    simpa only [u, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ha i).ne'), one_smul] using h
  exact norm_eq_of_gram (w := u) hx (Submodule.topologicalClosure_mono hs hy) hg he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
