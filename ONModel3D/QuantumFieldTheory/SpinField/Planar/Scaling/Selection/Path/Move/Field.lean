module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Step

/-! Transfer identities of analytic fields to coefficient arrays at a
moving table. Pointwise identities in a neighborhood are sufficient.
The estimates are uniform over the tested displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {W : E → F} {U : FormalMultilinearSeries ℝ E F} {c : E}

structure Evaluates (l : Filter ι) (a : ι → ℝ) (p : Family ι X E) (W : E → F)
    (A : Family ι X F) : Prop where
  bounded : BoundedCoeff l A
  value : ∀ y : ι × X → X, y =O[l ×ˢ ⊤] (a ∘ Prod.fst) →
    Agree (l ×ˢ ⊤) (a ∘ Prod.fst) (values (A ∘ Prod.fst) (fun _ => y))
      (fun m z => W (jet (p ∘ Prod.fst) m y z))

namespace Evaluates

theorem field [CompleteSpace F] (h : HasFPowerSeriesAt W U c)
    (hp : BoundedCoeff l p) (hc : Tendsto (fun i => origin (p i)) l (𝓝 c))
    (ha : Tendsto a l (𝓝 0)) :
    Evaluates l a p W (fun i => substitute U c (p i)) := by
  obtain ⟨_,h'⟩ := h
  refine ⟨bounded_substitute h' hp hc, fun y hy => ?_⟩
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  exact values_field h'.hasFPowerSeriesAt (bounded_reindex hp ht)
    (hc.comp ht) (ha.comp ht) (y := fun _ => y) (Eventually.of_forall fun _ => hy)

theorem constant (P : G →L[ℝ] F) :
    Evaluates l a p (fun _ => P) (fixed X P) := by
  refine ⟨bounded_constant _, fun y _ => Agree.eq fun m => Eventually.of_forall fun z => ?_⟩
  simp only [values, jet_eq_sum, sum_range_succ', term, Function.comp_apply,
    fixed, constFormalMultilinearSeries_apply_succ, _root_.zero_apply, sum_const_zero, zero_add]
  rfl

theorem compose {A : Family ι X (F →L[ℝ] H)} {B : Family ι X (G →L[ℝ] F)}
    {L : E → F →L[ℝ] H} {K : E → G →L[ℝ] F}
    (hA : Evaluates l a p L A) (hB : Evaluates l a p K B)
    (ha : Tendsto a l (𝓝 0)) :
    Evaluates l a p (fun z => (L z).comp (K z)) (A ⋄ B) := by
  refine ⟨chain_bounded hA.bounded hB.bounded, fun y hy => ?_⟩
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have hz := hy.trans_tendsto (ha.comp ht)
  have hb := bounded_reindex hB.bounded ht
  have hc := bounded_reindex hA.bounded ht
  have h₁ := hA.value y hy
  have h₂ := hB.value y hy
  let M := ContinuousLinearMap.compL ℝ G F H
  let C := fun z : ι × X => M.compFormalMultilinearSeries ((A ∘ Prod.fst) z)
  have he : Close (l ×ˢ ⊤) (a ∘ Prod.fst) ((A ⋄ B) ∘ Prod.fst)
      (Series.apply C (B ∘ Prod.fst)) := by
    refine Close.of_diag fun i n v => ?_
    rw [Function.comp_apply, chain, Series.diag, Series.apply, Series.diag]
    rfl
  have hv := values_action (bounded_linear M hc) hb (ha.comp ht) (y := fun _ => y)
    (Eventually.of_forall fun _ => hy)
  rw [values_linear] at hv
  refine (values_close he (ha.comp ht) (y := fun _ => y)
    (Eventually.of_forall fun _ => hy)).trans (hv.trans ?_)
  refine h₁.compose h₂ ?_ (Eventually.of_forall fun m => hb.jet_le hz m)
  filter_upwards [h₁.symm 0] with m hm
  simp only [pow_zero] at hm
  exact (hm.add (hc.jet_le hz m)).congr_left fun _ => sub_add_cancel _ _

theorem close {A B : Family ι X F} {K : E → F}
    (hA : Evaluates l a p W A) (hB : Evaluates l a p K B)
    (hp : BoundedCoeff l p) (hc : Tendsto (fun i => origin (p i)) l (𝓝 c))
    (ha : PositiveScale l a) (he : W =ᶠ[𝓝 c] K) :
    Close l a A B := by
  refine close_values hA.bounded hB.bounded ha ?_
  intro y hy
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  refine (hA.value y hy).trans (Agree.trans (Agree.eq fun m => ?_) (hB.value y hy).symm)
  exact (jet_limit (bounded_reindex hp ht) (hc.comp ht) (hy.trans_tendsto
    (ha.zero.comp ht)) m).eventually he

end Evaluates

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
