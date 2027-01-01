module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Graph

/-! The same bounded multiplier must work at all accuracies. Restrict its
output once, after forming the product with the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move

variable {X Y Z E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fixed_product (L : E →L[ℝ] V) (A : Family ℕ X (Z →L[ℝ] Y →L[ℝ] E))
    (d : Family ℕ X Z) (s n : ℕ) (x : X) :
    (fixed X L ⋄ Series.apply A d) s n (fun _ => x) =
      Series.apply (fixed X (ContinuousLinearMap.compL ℝ Y E V L) ⋄ A) d s n (fun _ => x) := by
  rw [fixed_row,Series.apply,Series.diag,Series.apply,Series.diag]
  ext y
  simp only [ContinuousLinearMap.comp_apply,_root_.sum_apply,map_sum,ContinuousLinearMap.id_apply,
    fixed_row]
  rfl

variable {κ : Type*} {F : Flow.Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {P Q : Family ℕ X (Y →L[ℝ] Table.Map F.Tone)}
    {A : Family ℕ X (Z →L[ℝ] Y →L[ℝ] Table.Map F.Tone)}
    {d : Family ℕ X Z} {u v : ℝ}

theorem OnGraphs.modulo (h : OnGraphs l w F (P-Q-Series.apply A d))
    (hw : PositiveScale l w) (hu : u < v)
    (hp : BoundedCoeff l P) (hq : BoundedCoeff l Q)
    (ha : BoundedCoeff l A) (hd : BoundedCoeff l d) :
    Modulo l w d (fixed X (F.widen u v) ⋄ P) (fixed X (F.widen u v) ⋄ Q) := by
  let L := F.widen u v
  let M := ContinuousLinearMap.compL ℝ Y (Table.Map F.Tone) (Table.Map F.Tone) L
  have hb : BoundedCoeff l (fixed X M : Family ℕ X _) := bounded_constant _
  have hc := h.close hw hu (bounded_sub (bounded_sub hp hq) (bounded _ ha hd))
  refine ⟨fixed X M ⋄ A,chain_bounded hb ha,fun n N => ?_⟩
  refine (hc n N).congr_left fun z => ?_
  simp only [Pi.zero_apply,FormalMultilinearSeries.zero_apply,_root_.zero_apply,sub_zero,
    Pi.sub_apply,FormalMultilinearSeries.sub_apply,_root_.sub_apply]
  rw [← fixed_product L A d,fixed_row,fixed_row,fixed_row,fixed_row]
  ext y
  simp only [Pi.sub_apply,FormalMultilinearSeries.sub_apply,_root_.sub_apply,
    ContinuousLinearMap.comp_apply,map_sub]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
