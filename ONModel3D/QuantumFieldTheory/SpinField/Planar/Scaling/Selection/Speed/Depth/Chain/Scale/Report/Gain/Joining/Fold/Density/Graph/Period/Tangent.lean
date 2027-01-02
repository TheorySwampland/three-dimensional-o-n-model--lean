module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Differential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Matrix

/-! Differentiate a translation before passing to the drift quotient. The coefficient comparison for operators uses a second independent unit direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Asymptotics Meet Meet.Green Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology

variable {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ι} {w : ι → ℝ}
    {d : ι → X} {p q : Family ι X Y}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem tangent_translation (hw : PositiveScale l w) (hd : d =O[l] w)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) (h : Translates l w d p q) :
    Translates l w d (derivative p) (derivative q) := by
  have hd' := hd.trans_tendsto hw.zero
  refine Translates.of_evaluation (bounded_deriv hp) (bounded_deriv hq) hw hd' ?_
  intro y hy
  change Agree (l ×ˢ ⊤) (w ∘ Prod.fst)
    (fun m => jet (derivative q ∘ Prod.fst) m y)
    (fun m => jet (derivative p ∘ Prod.fst) m (fun z => d z.1 + y z))
  refine Agree.operator ?_
  let r := (l ×ˢ (⊤ : Filter X)) ×ˢ (⊤ : Filter X)
  let t := fun z : (ι × X) × X => z.1.1
  let a := w ∘ t
  let Y₀ := fun z : (ι × X) × X => y z.1
  have ht : Tendsto t r l := tendsto_fst.comp tendsto_fst
  have ha : PositiveScale r a := ⟨ht.eventually hw.pos,hw.zero.comp ht⟩
  have hY : Y₀ =O[r] a := hy.comp_tendsto tendsto_fst
  have hP : Controlled r (Lag.Recenter.radius a) (p ∘ t) :=
    fun n => slow_of_bound (Lag.Recenter.positive ha) (bounded_reindex hp ht n)
  have hQ : Controlled r (Lag.Recenter.radius a) (q ∘ t) :=
    fun n => slow_of_bound (Lag.Recenter.positive ha) (bounded_reindex hq ht n)
  refine Lag.Recenter.derivative_agree (d := 0) ha hQ hP hY ((hd.comp_tendsto ht).add hY)
    ?_ norm_direction
  intro z hz N
  have he := h.values_at hp hq hw.zero hd' ht (z := fun _ => Y₀ + z)
    (Eventually.of_forall fun _ => hY.add hz)
  filter_upwards [he N] with m hm
  refine hm.congr_left fun u => ?_
  simp only [Move.values,jet,Pi.zero_apply,zero_add,Pi.add_apply,add_assoc,Y₀,t,Function.comp_apply]

private theorem jacobian_jet (p : Family ι X (X →L[ℝ] X))
    (m : ℕ) (y : ι × X → X) (z : ι × X) :
    jet ((Series.identity ι X X + p) ∘ Prod.fst) m y z =
      ContinuousLinearMap.id ℝ X + jet (p ∘ Prod.fst) m y z := by
  simp only [jet_eq_sum,term,Function.comp_apply,Pi.add_apply,FormalMultilinearSeries.add_apply,
    _root_.add_apply,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos m))]
  · rfl
  intro i _ hi
  rw [Series.identity,constFormalMultilinearSeries_apply_of_ne_zero hi,_root_.zero_apply]

theorem augmented_translation {p q : Family ι X (X →L[ℝ] X)}
    (hw : PositiveScale l w) (hd : d =O[l] w)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) (h : Translates l w d p q) :
    Translates l w d (Series.identity ι X X + p) (Series.identity ι X X + q) := by
  have hd' := hd.trans_tendsto hw.zero
  have hi : BoundedCoeff l (Series.identity ι X X) := bounded_identity
  refine Translates.of_evaluation (bounded_add hi hp) (bounded_add hi hq) hw hd' ?_
  intro y hy N
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have he := h.values_at hp hq hw.zero hd' ht (z := fun _ => y) (Eventually.of_forall fun _ => hy)
  filter_upwards [he N] with m hm
  refine hm.congr_left fun z => ?_
  rw [jacobian_jet,jacobian_jet,add_sub_add_left_eq_sub]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
