module

public import ONModel3D.StatisticalMechanics.FixedCenter.Monotone
public import ONModel3D.StatisticalMechanics.FixedCenter.ExteriorLaw

/-! Two aligned boundary conditions bound a fixed zero-field observation.
The exterior extension of the free pattern is arbitrary. See (1) and (2) of
center-plane/twoblock.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Radial
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {A : Finset (Fin N)} {V : Type}

variable {D : Split A i j} {β b t : ℝ} {Λ Ω : Finset Site}

theorem test_upper (hP : Ordered D.P) (hQ : Ordered D.Q) (hβ : 0 ≤ β)
    (ht : t ∈ Set.Icc (-1:ℝ) 1) {p q : Letters Site} (hp : support p ⊆ Λ) (hq : support q ⊆ Λ)
    (h : neighborhood Λ ⊆ Ω) (σ : SpinConfiguration N) :
    (∫ τ, test D t p q τ ∂(volumeLaw β Ω 0 σ).toMeasure) ≤
      ∫ τ, test D t p q τ ∂(aligned β i Λ).toMeasure := by
  have hp' := hp.trans ((subset_neighborhood Λ).trans h)
  have hq' := hq.trans ((subset_neighborhood Λ).trans h)
  rw [integral_test_fill_eq D t p q Ω hp' hq' β 0 σ (fun _ => poleSpin i)]
  let F : C(SpinConfiguration N,ℝ) := ⟨_, continuous_test D t p q⟩
  have h0 : base 0 i = 0 := by ext; simp [base]
  rw [← h0]
  refine integral_le_aligned i β 0 h F ?_
  have he (η : Pattern N Ω) : F (fillRegion Ω (fun _ => poleSpin i) η) =
      test D t (restrict p Ω hp') (restrict q Ω hq') η := test_fill D t p q Ω hp' hq' _ _
  simp_rw [he]
  exact monotone_test hP hQ hβ le_rfl ht _ _ (outside Λ Ω)

theorem test_lower (hP : Ordered D.P) (hQ : Ordered D.Q) (hβ : 0 ≤ β)
    (ht : t ∈ Set.Icc (-1:ℝ) 1) {p q : Letters Site} (hp : support p ⊆ Λ) (hq : support q ⊆ Λ)
    (h : neighborhood Λ ⊆ Ω) (σ : SpinConfiguration N) :
    (∫ τ, test D t p q τ ∂(aligned β j Λ).toMeasure) ≤
      ∫ τ, test D t p q τ ∂(volumeLaw β Ω 0 σ).toMeasure := by
  have ht' : -t ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hh := test_upper (D := swap D) hQ hP hβ ht' hq hp h σ
  simpa only [test_swap, integral_neg, neg_le_neg_iff] using hh

theorem test_move (hP : Ordered D.P) (hQ : Ordered D.Q) (hβ : 0 ≤ β)
    (ht : t ∈ Set.Icc (-1:ℝ) 1) {p q : Letters Site} (hp : support p ⊆ Λ) (hq : support q ⊆ Λ)
    (a : Site) (h : neighborhood (move a Λ) ⊆ Ω) (σ : SpinConfiguration N) :
    (∫ τ, test D t p q τ ∂(translate a (volumeLaw β Ω 0 σ)).toMeasure) ∈ Set.Icc
      (∫ τ, test D t p q τ ∂(aligned β j Λ).toMeasure)
      (∫ τ, test D t p q τ ∂(aligned β i Λ).toMeasure) := by
  rw [integral_translate a _ (continuous_test D t p q), ← integral_aligned_move D t p q β j a Λ,
    ← integral_aligned_move D t p q β i a Λ]
  simp only [test_shift]
  exact ⟨test_lower hP hQ hβ ht (test_subset_move a hp) (test_subset_move a hq) h σ,
    test_upper hP hQ hβ ht (test_subset_move a hp) (test_subset_move a hq) h σ⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
