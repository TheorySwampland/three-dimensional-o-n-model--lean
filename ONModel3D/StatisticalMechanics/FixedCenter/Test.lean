module

public import ONModel3D.StatisticalMechanics.FixedCenter.Contrast
public import ONModel3D.StatisticalMechanics.FixedCenter.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Torus

/-! The paired monomials in center-plane/twoblock.md, lines 9–15 and 34–41.
The support is recorded by the two lists of sites. -/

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

variable (D : Split A i j)

def first (p : Letters V) (s : V → Spin N) : ℂ := word p (fun v => (D.coord (s v)).1)

def second (q : Letters V) (s : V → Spin N) : ℂ := word q (fun v => (D.coord (s v)).2)

def joint (p q : Letters V) (s : V → Spin N) : ℂ := first D p s * second D q s

def test (t : ℝ) (p q : Letters V) (s : V → Spin N) :=
  score t p q (D.coord ∘ s)

theorem test_eq (t : ℝ) (p q : Letters V) (s : V → Spin N) :
    test D t p q s = contrast t (first D p s).re (second D q s).re := rfl

theorem test_swap (t : ℝ) (p q : Letters V) (s : V → Spin N) :
    test (swap D) (-t) q p s = -test D t p q s :=
  contrast_swap t (first D p s).re (second D q s).re

theorem continuous_first (p : Letters V) : Continuous (first D p) :=
  (continuous_word p).comp (continuous_pi fun v =>
    (D.cont.comp (continuous_apply v)).fst)

theorem continuous_second (q : Letters V) : Continuous (second D q) :=
  (continuous_word q).comp (continuous_pi fun v =>
    (D.cont.comp (continuous_apply v)).snd)

theorem continuous_joint (p q : Letters V) : Continuous (joint D p q) :=
  (continuous_first D p).mul (continuous_second D q)

theorem continuous_test (t : ℝ) (p q : Letters V) : Continuous (test D t p q) :=
  (continuous_score t p q).comp (continuous_pi fun v => D.cont.comp (continuous_apply v))

theorem coord_injective : Function.Injective D.coord := by
  intro s t h
  have he (a b : Spin N) : ⟪a.val,b.val⟫_ℝ =
      pair (D.coord a).1 (D.coord b).1 + pair (D.coord a).2 (D.coord b).2 :=
    by rw [D.left, D.right, proj_add_compl]
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [he, h, sub_self]

structure Mirrors (D : Split A i j) : Prop where
  first : ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, ∀ s,
    D.coord (rotateSpin U s) =
      (((D.coord s).1.1,-(D.coord s).1.2),(D.coord s).2)
  second : ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, ∀ s,
    D.coord (rotateSpin U s) =
      ((D.coord s).1,(D.coord s).2.1,-(D.coord s).2.2)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
