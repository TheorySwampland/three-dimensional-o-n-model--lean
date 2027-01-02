module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Length.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Cost.Initial

/-! Replace just the bounded words used by the program and by its wall matrices.
The continuation outside that range is irrelevant to the finished value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Cost

open Network Contact Finset WordJet PowerSeries
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {t : F.Tone} {f g : Words t → Direction}
    {η H ε : ℝ} {j k L N : ℕ}

def patch {I : Type} (n : ℕ) (f g : Multiset I → Direction) (w : Multiset I) :=
  if w.card ≤ n then g w else f w

omit [Fintype κ] [DecidableEq κ] in
theorem near_patch (hη : 0 ≤ η)
    (h : ∀ w, Ready ε t j w → w.card ≤ N → testNorm k 1 (f w - g w) ≤ η) :
    Near t ε j k f (patch N f g) η := by
  intro w hw
  by_cases hn : w.card ≤ N
  · rw [patch,ite_eq_left hn]
    exact h w hw hn
  rw [patch,ite_eq_right hn,sub_self,map_zero]
  exact hη

theorem restore (hw : (b.scheme (form t)).Bounded L H) (hv : Contact.Valid b t ε j)
    (ha : 1 < F.protect) (hb : F.protect^2 < F.ratio.val) (ht : t.val.val.1 ≤ N)
    (f g : Words t → Direction) :
    (code b t).finish C (fill b t (patch (Length.limit L N) f g)) =
      (code b t).finish C (fill b t g) := by
  have he (i : (code b t).I) (z : Contact.Slot t) (hz : z ∈ (code b t).factors i) :
      fill b t (patch (Length.limit L N) f g) z = fill b t g z := by
    rcases z with w|⟨r,l,x,y⟩
    · exact ite_eq_left (Length.factor hw ha hb ht i hz)
    have hl := (hv i _ hz).1
    have hm : (wall b t r l).matrix C (patch (Length.limit L N) f g) =
        (wall b t r l).matrix C g := by
      refine Matrix.ext fun u v => ?_
      rw [Cut.Wall.matrix,Cut.Wall.matrix,Matrix.of_apply,Matrix.of_apply,
        Cut.Program.mean,Cut.Program.mean]
      refine sum_congr rfl fun d _ => congrArg (_ * ·) ?_
      exact ite_eq_left (Length.wall (N := N) (hw r l hl) u v d)
    rw [fill,fill,hm]
  rw [Cut.Program.finish_eq_sum,Cut.Program.finish_eq_sum]
  refine sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  exact prod_congr rfl fun j _ => he i _ ((code b t).item_mem i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Cost
end
