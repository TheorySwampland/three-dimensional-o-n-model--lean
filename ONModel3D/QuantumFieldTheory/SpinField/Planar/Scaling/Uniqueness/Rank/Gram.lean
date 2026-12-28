module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Topology.Instances.Matrix

/-! Lower semicontinuity of the span dimension from scalar Gram
entries, even when the ambient inner product space varies with the law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank

open Filter Module Submodule Set
open scoped Topology InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

theorem lower (w : ∀ x, I → E x)
    (hf : ∀ x, FiniteDimensional ℝ (span ℝ (range (w x))))
    (hc : ∀ i j, Continuous (fun x => ⟪w x i,w x j⟫_ℝ)) (p : X) :
    ∀ᶠ q in 𝓝 p, finrank ℝ (span ℝ (range (w p))) ≤
      finrank ℝ (span ℝ (range (w q))) := by
  classical
  let := hf p
  obtain ⟨s,hs,hk,_,hi⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ (range (w p))
  choose a ha using fun i : ↥s => hs i.property
  let G := fun x => (Matrix.gram ℝ (fun i : ↥s => w x (a i))).det
  have hG : Continuous G := by
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => hc (a i) (a j)
  have hp : G p ≠ 0 := by
    apply Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
    have he : (fun i : ↥s => w p (a i)) = fun i => i.val := funext ha
    rw [he]
    exact hi
  filter_upwards [hG.continuousAt.eventually_ne hp] with q hq
  let := hf q
  have hl : LinearIndependent ℝ (fun i : ↥s => w q (a i)) :=
    Matrix.linearIndependent_of_det_gram_ne_zero hq
  rw [← hk,← Fintype.card_coe,← finrank_span_eq_card hl]
  exact Submodule.finrank_mono (span_mono (by
    rintro _ ⟨i,rfl⟩
    exact mem_range_self _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank
