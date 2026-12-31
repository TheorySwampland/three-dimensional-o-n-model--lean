module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Terminal

/-! The scalar denominator cannot vanish along a finite sequence of actual scale changes. Only separated products are transported between algebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

/-- Index sets, representation algebras and terminal linear forms may change with scale.
The matching condition compares individual compatible products before summation. -/
inductive Reduction : ∀ {I A : Type} [CommRing A] [Algebra ℂ A],
    Gas I → Finset I → (I → A) → (A →ₗ[ℂ] ℂ) → Prop
  | done {I A : Type} [CommRing A] [Algebra ℂ A] {G : Gas I} {S : Finset I}
      {V : I → A} {φ : A →ₗ[ℂ] ℂ} (hφ : φ 1 = 1) (he : EndCost G S V φ < 1) :
      Reduction G S V φ
  | step {I X Y A E : Type} [CommRing A] [Algebra ℂ A] [CommRing E] [Algebra ℂ E]
      {G : Gas I} {S : Finset I} {V : I → A} {φ : A →ₗ[ℂ] ℂ}
      {U : I → Finset Y} {N : Y → Finset Y} {m rank : I → ℕ} {B : ℝ} {a : I → ℂ}
      {H : Gas X} {P : I → Finset X} {W : Finset X → E} {ψ : E →ₗ[ℂ] ℂ}
      (h : Local G S U N m B a) (hr : Set.InjOn rank ↑S)
      (hp : ∀ i j, G.clash i j → ¬ H.Apart (P i) (P j))
      (he : ∀ t ∈ (blocks H).families (parents H P G S),
        φ (∏ i ∈ t, coarse H P G S rank a V i) = ψ (∏ i ∈ t, W i))
      (rest : Reduction (blocks H) (parents H P G S) W ψ) :
      Reduction G S V φ

variable {I A E : Type} [CommRing A] [Algebra ℂ A] [CommRing E] [Algebra ℂ E]
    {G : Gas I} {S : Finset I} {V : I → A} {φ : A →ₗ[ℂ] ℂ}

theorem commute {W : I → E} {ψ : E →ₗ[ℂ] ℂ}
    (he : ∀ t ∈ G.families S, φ (∏ i ∈ t, V i) = ψ (∏ i ∈ t, W i)) :
    φ (G.partition V S) = ψ (G.partition W S) := by
  rw [Gas.partition,Gas.partition,map_sum,map_sum]
  exact sum_congr rfl he

theorem Reduction.nonzero (h : Reduction G S V φ) : φ (G.partition V S) ≠ 0 := by
  induction h with
  | done hφ he => exact end_ne hφ he
  | step h hr hp he _ ih =>
    rw [h.coarse hr hp,map_smul,smul_eq_mul,commute he]
    exact mul_ne_zero (Complex.exp_ne_zero _) ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
