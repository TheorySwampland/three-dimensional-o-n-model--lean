module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Family

/-! A signed spatial permutation preserves the breadth of each individual
family. Its integer reading time, including that of a Gram entry, is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Network Network.Flow
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
open scoped Classical

variable (a : Group3)

theorem breadth (B : ℝ) (w : Family) :
    Flow.breadth B (Cube.family a w).2 = Flow.breadth B w.2 := by
  apply le_antisymm
  · refine breadth_le (breadth_nonneg B w.2) (fun i => ?_) (fun i j => ?_)
    · exact (Cube.last a (w.2 i) B).trans_le (last_le_breadth B w.2 i)
    exact (Cube.gap a (w.2 i) (w.2 j)).trans_le (distance_le_breadth B w.2 i j)
  refine breadth_le (breadth_nonneg B (Cube.family a w).2) (fun i => ?_) (fun i j => ?_)
  · exact (Cube.last a (w.2 i) B).symm.trans_le (last_le_breadth B (Cube.family a w).2 i)
  exact (Cube.gap a (w.2 i) (w.2 j)).symm.trans_le (distance_le_breadth B (Cube.family a w).2 i j)

theorem period (B b : ℝ) (w : Family) :
    Flow.period B b (Cube.family a w) = Flow.period B b w := by
  rw [Flow.period,Flow.period,breadth]

theorem scale (r : Critical.Spacing) (z : Item) :
    (Cube.item a z).scale r = Cube.item a (z.scale r) := by
  cases z <;> simp only [Cube.item,Item.scale,Sum.map_inl,Sum.map_inr,map_smul]

theorem shrink (B b : ℝ) (hb : 0 < b) (w : Family) :
    Flow.shrink B b hb (Cube.family a w) = Cube.family a (Flow.shrink B b hb w) := by
  rw [Flow.shrink,period]
  exact Sigma.ext rfl (heq_of_eq (funext fun i => scale a _ (w.2 i)))

theorem expense (B : ℝ) (w : Family) :
    Flow.expense B (Cube.family a w).2 = Flow.expense B w.2 := by
  rw [Flow.expense,Flow.expense,breadth]
  simp only [count,gaps,Cube.family,Function.comp_apply,Cube.marks,Cube.first,Cube.center_item]
  rw [Cube.omega_turn a.1 (fun i => (w.2 i).center)]
  rfl

variable {κ : Type} {F : Frame κ}

def tone (t : F.Tone) : F.Tone :=
  ⟨⟨Cube.family a t.val.val,Cube.legal a t.val.property.1,
    by rw [breadth]; exact t.val.property.2⟩,Cube.tuned a t.property⟩

theorem size (t : F.Tone) : F.size (tone a t) = F.size t :=
  expense a F.ratio.val t.val.val

theorem kinds (w : Family) :
    Flow.kinds (Cube.family a w) = Flow.kinds w := funext fun i => Cube.marks a (w.2 i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
