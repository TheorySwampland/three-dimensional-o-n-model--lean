module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Drive

/-! Transfer a bounded readout and a continuous bilinear operation to the same moving evaluation. Both coefficient series are evaluated on the original chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open scoped Topology

variable {X V H U E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ}
    {p : Family ℕ X V} {A : Family ℕ X H} {B : Family ℕ X U}
    {f : V → H} {g : V → U}

theorem linear (M : H →L[ℝ] E) (h : Evaluates l w p f A) :
    Evaluates l w p (fun z => M (f z)) (Move.read M A) := by
  refine ⟨bounded_linear M h.bounded,fun y hy => ?_⟩
  change Agree _ _ (values (fun z : ℕ × X => M.compFormalMultilinearSeries (A z.1))
    (fun _ => y)) _
  rw [values_linear]
  exact (h.value y hy).linear M

theorem bilinear (M : H →L[ℝ] U →L[ℝ] E) (hw : PositiveScale l w)
    (ha : Evaluates l w p f A) (hb : Evaluates l w p g B) :
    Evaluates l w p (fun z => M (f z) (g z)) (Series.product M A B) := by
  refine ⟨Series.bounded M ha.bounded hb.bounded,fun y hy => ?_⟩
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have hz := hy.trans_tendsto (hw.zero.comp ht)
  have h₁ := linear M ha
  have hc := bounded_reindex h₁.bounded ht
  have hd := bounded_reindex hb.bounded ht
  have he : Close (l ×ˢ (⊤ : Filter X)) (w ∘ Prod.fst) ((Series.product M A B) ∘ Prod.fst)
      (Series.apply (Move.read M A ∘ Prod.fst) (B ∘ Prod.fst)) := by
    refine Close.of_diag fun i n x => ?_
    rw [Function.comp_apply,Series.diag,Series.apply,Series.diag]
    rfl
  have hu := values_action hc hd (hw.zero.comp ht) (y := fun _ => y)
    (.of_forall fun _ => hy)
  refine (values_close he (hw.zero.comp ht) (y := fun _ => y)
    (.of_forall fun _ => hy)).trans (hu.trans ?_)
  refine (h₁.value y hy).action (hb.value y hy) ?_ (.of_forall fun m => hd.jet_le hz m)
  filter_upwards [(h₁.value y hy).symm 0] with m hm
  simp only [pow_zero] at hm
  exact (hm.add (hc.jet_le hz m)).congr_left fun _ => sub_add_cancel _ _

theorem writes {K : V → H} (h : Evaluates l w p f A) (he : ∀ z, f z = K z) :
    Evaluates l w p K A := (funext he) ▸ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
