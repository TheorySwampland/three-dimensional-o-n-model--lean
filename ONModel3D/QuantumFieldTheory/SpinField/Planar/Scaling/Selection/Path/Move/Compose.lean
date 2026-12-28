module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Calibration

/-! Compose analytic fields on moving series and retain the actual limiting origins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι X E F G V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {w : ι → ℝ} {p : Family ι X E} {r : Family ι X F}
    {q : Family ι X V} {s : Family ι X G}
    {W : E → F} {T : F → G} {o : E}

namespace Evaluates

theorem self (hp : BoundedCoeff l p) : Evaluates l w p id p :=
  ⟨hp,fun _ _ => Agree.refl _⟩

theorem linear (L : E →L[ℝ] F) (hp : BoundedCoeff l p) :
    Evaluates l w p L (read L p) := by
  refine ⟨bounded_linear L hp,fun y _ => Agree.eq fun m => Eventually.of_forall fun z => ?_⟩
  exact Secant.linear_jet L (p ∘ Prod.fst) m y z

theorem limit (h : Evaluates l w p W r) (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (hw : Tendsto w l (𝓝 0)) (hW : ContinuousAt W o) :
    Tendsto (fun n => origin (r n)) l (𝓝 (W o)) := by
  let z := fun _ : ι × X => (0:X)
  obtain ⟨m,hm⟩ := (h.value z (isBigO_zero _ _) 1).exists
  have ht : Tendsto (fun i : ι => (i,(0:X))) l (l ×ˢ ⊤) := tendsto_id.prodMk tendsto_top
  have hh : (fun n => origin (r n) - W (origin (p n))) =O[l] w := by
    simpa only [values,z,jet_at_zero,pow_one,Function.comp_def] using! hm.comp_tendsto ht
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using!
    (hh.trans_tendsto hw).add (hW.tendsto.comp ho)

theorem bind (h : Evaluates l w p W r) (h' : Evaluates l w r T s)
    (hp : BoundedCoeff l p) (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (hw : Tendsto w l (𝓝 0)) (hW : ContinuousAt W o) (hT : AnalyticAt ℝ T (W o)) :
    Evaluates l w p (T ∘ W) s := by
  refine ⟨h'.bounded, fun y hy => ?_⟩
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have hy' := hy.trans_tendsto (hw.comp ht)
  refine (h'.value y hy).trans ((h.value y hy).analytic hT ?_ ?_)
  · exact Eventually.of_forall fun m =>
      jet_limit (bounded_reindex h.bounded ht) ((h.limit ho hw hW).comp ht) hy' m
  · exact Eventually.of_forall fun m =>
      hW.tendsto.comp (jet_limit (bounded_reindex hp ht) (ho.comp ht) hy' m)

theorem combine {U : E → V} (h : Evaluates l w p W r)
    (h' : Evaluates l w p U q) (L : F →L[ℝ] G) (K : V →L[ℝ] G) :
    Evaluates l w p (fun v => L (W v) + K (U v)) (read L r + read K q) := by
  refine ⟨bounded_add (bounded_linear L h.bounded) (bounded_linear K h'.bounded),fun y hy => ?_⟩
  have he := ((h.value y hy).linear L).add ((h'.value y hy).linear K)
  intro N
  filter_upwards [he N] with m hm
  refine hm.congr_left fun z => ?_
  change _ = jet (read L (r ∘ Prod.fst) + read K (q ∘ Prod.fst)) m y z - _
  rw [Secant.jet_add]
  unfold read
  rw [Secant.linear_jet,Secant.linear_jet]
  rfl

end Evaluates

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
