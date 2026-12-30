module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update

/-! A posterior in a block depends only on the ring around it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Posterior

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Filter StatisticalMechanics NonGaussian
open StatisticalMechanics.FixedCenter.Five
open scoped ProbabilityTheory

variable {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u)) (y : I × Fin 2 → ℝ)

variable {Λ B : Finset Site} {σ τ : SpinConfiguration 2} {F : Observable} {A : ℝ}

theorem conditioned_congr (h : ∀ x ∉ Λ, σ x = τ x) :
    conditioned β S hS y Λ σ = conditioned β S hS y Λ τ := by
  have he : σ = fillRegion Λ τ (Λ.restrict σ) := by
    funext x
    by_cases hx : x ∈ Λ
    · simp [fillRegion, hx]
    simp only [fillRegion, dite_eq_right hx, h x hx]
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro X
  rw [he]
  exact conditioned.integral_fill S hS y Λ X.continuous.measurable τ _

private theorem equal_pattern (hστ : ∀ x ∈ B, σ x = τ x) (η : Pattern 2 Λ)
    {X : Observable} (hX : DependsOn X (↑(Λ ∪ B) : Set Site)) :
    X (fillRegion Λ σ η) = X (fillRegion Λ τ η) := by
  apply hX
  intro x hx
  by_cases h : x ∈ Λ
  · simp [fillRegion, h]
  simp only [fillRegion, dite_eq_right h]
  exact hστ x ((Finset.mem_union.mp hx).resolve_left h)

private theorem exterior_pattern (σ : SpinConfiguration 2) (η : Pattern 2 Λ)
    {X : Observable} (hX : DependsOn X (Λ : Set Site)ᶜ) :
    X (fillRegion Λ σ η) = X σ := by
  apply hX
  intro x hx
  simp only [fillRegion, dite_eq_right (show x ∉ Λ from hx)]

private theorem likelihood_ratio (hστ : ∀ x ∈ B, σ x = τ x)
    (hsup : ∀ u, DependsOn (S u) (Λ : Set Site)ᶜ ∨ DependsOn (S u) (↑(Λ ∪ B) : Set Site)) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : Pattern 2 Λ,
      likelihood S y (fillRegion Λ σ η) = c * likelihood S y (fillRegion Λ τ η) := by
  let ξ := Λ.restrict σ
  let U (x : SpinConfiguration 2) (η : Pattern 2 Λ) (u : I × Fin 2) :=
    (y u - S u (fillRegion Λ x η)) ^ 2
  have he (η : Pattern 2 Λ) (u : I × Fin 2) :
      U σ η u + U τ ξ u = U σ ξ u + U τ η u := by
    rcases hsup u with h | h
    · simp only [U, exterior_pattern _ _ h]
    simp only [U, equal_pattern hστ _ h, add_comm]
  let L := fun x η => likelihood S y (fillRegion Λ x η)
  have hp (x η) : 0 < L x η := likelihood_pos _ _ _
  refine ⟨L σ ξ / L τ ξ, div_pos (hp ..) (hp ..), fun η => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (hp τ ξ).ne']
  have ha := Finset.sum_congr (show (Finset.univ : Finset (I × Fin 2)) = Finset.univ from rfl) (fun u _ => he η u)
  simp only [Finset.sum_add_distrib] at ha
  dsimp only [L, likelihood]
  rw [← Real.exp_add, ← Real.exp_add]
  apply congrArg Real.exp
  dsimp only [U] at ha
  linarith only [ha]

private theorem rescale_average {G : Observable} {c : ℝ}
    (hB : neighborhood Λ \ Λ ⊆ B) (hστ : ∀ x ∈ B, σ x = τ x) (hg : Measurable G)
    (he : ∀ η, G (fillRegion Λ σ η) = c * G (fillRegion Λ τ η)) :
    gibbsAverage β Λ G σ = c * gibbsAverage β Λ G τ := by
  let ρ := fillRegion Λ τ (Λ.restrict σ)
  have hn (x : Site) (hx : x ∈ neighborhood Λ) : σ x = ρ x := by
    by_cases h : x ∈ Λ
    · simp [ρ, fillRegion, h]
    simp only [ρ, fillRegion, dite_eq_right h]
    exact hστ x (hB (Finset.mem_sdiff.mpr ⟨hx, h⟩))
  have hw (η) : QFTModel.ONModel3D.weight β Λ (fun i => (σ i).val) η =
      QFTModel.ONModel3D.weight β Λ (fun i => (τ i).val) η := by
    rw [PhaseDiagram.weight_eq_of_neighborhood hn β]
    simp only [ρ, weight_fill, fill_twice]
  simp only [gibbsAverage_finite hg, finiteExpectation, hw, he, mul_assoc,
    integral_const_mul, mul_div_assoc]

theorem conditioned_local (hB : neighborhood Λ \ Λ ⊆ B) (hστ : ∀ x ∈ B, σ x = τ x)
    (hsup : ∀ u, DependsOn (S u) (Λ : Set Site)ᶜ ∨ DependsOn (S u) (↑(Λ ∪ B) : Set Site))
    (hF : Gap.Report.Test F A) (hdep : DependsOn F (Λ : Set Site)) :
    (∫ ω, F ω ∂(conditioned β S hS y Λ σ).toMeasure) =
      ∫ ω, F ω ∂(conditioned β S hS y Λ τ).toMeasure := by
  obtain ⟨c, hc, he⟩ := likelihood_ratio S y hστ hsup
  have hl := measurable_likelihood hS y
  have hn (η : Pattern 2 Λ) :
      F (fillRegion Λ σ η) * likelihood S y (fillRegion Λ σ η) =
        c * (F (fillRegion Λ τ η) * likelihood S y (fillRegion Λ τ η)) := by
    have hx : F (fillRegion Λ σ η) = F (fillRegion Λ τ η) := by
      apply hdep
      intro i hi
      simp [fillRegion, show i ∈ Λ from hi]
    rw [he, hx, mul_left_comm]
  have ha := rescale_average (β := β) (G := fun ω => F ω * likelihood S y ω) hB hστ (hF.1.mul hl) hn
  rw [conditioned.integral, conditioned.integral, ha, rescale_average hB hστ hl he,
    mul_div_mul_left _ _ hc.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior
end
