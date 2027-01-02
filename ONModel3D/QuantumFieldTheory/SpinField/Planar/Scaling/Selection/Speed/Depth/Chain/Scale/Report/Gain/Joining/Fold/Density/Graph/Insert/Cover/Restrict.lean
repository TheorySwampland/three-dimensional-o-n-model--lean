module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Insert.Cover.Wall

/-! Changes of the inserted functional away from the printed
support leave the entire differential unchanged. The statement
also covers the inserted factor in a differentiated inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover

open Finset Network Diagram Cut WordJet
open Flow.Mark (Book)
open Contact (Words form code wall)
open PowerSeries (C)
open scoped Classical

variable {κ : Type} [Fintype κ] {s : Shape} {F : Flow.Frame κ}
    (b : Book κ) (t : F.Tone)

theorem branches (A B : ℝ) (x : Data s) (n : ℕ) (i : Branch s) :
    Printed b ((b.scheme s).build A B x n i) := by
  induction n generalizing i with
  | zero => exact Printed.word (zero b s)
  | succ n ih =>
    cases i with
    | inl i =>
      rw [Scheme.build,Scheme.step]
      apply Printed.word
      intro z hz
      obtain rfl := Multiset.mem_singleton.mp hz
      exact True.intro
    | inr i =>
      rw [Scheme.build,Scheme.step]
      apply Printed.packet
      exact Printed.join fun j => ih j.val

theorem program : Printed b (code b t) :=
  Printed.join fun j => branches b F.protect F.ratio.val (Tree.drawing t.val.val) _ j.val

variable [DecidableEq κ] (f h : Words t → Direction)

omit [DecidableEq κ] in
theorem matrix {h' : Words t → Direction} (he : ∀ u, Known b u → h u = h' u)
    (i : Chain (form t)) (l : ℕ) :
    (wall b t i l).matrix C h = (wall b t i l).matrix C h' := by
  ext a c : 1
  simp only [Wall.matrix,Matrix.of_apply,Program.mean]
  exact sum_congr rfl fun j _ => congrArg (_ * ·) (he _ ((pair b i l a c).free j))

theorem same {h' : Words t → Direction} (he : ∀ u, Known b u → h u = h' u) :
    differential b t f h = differential b t f h' := by
  rw [differential_apply,differential_apply,terms,terms]
  refine sum_congr rfl fun i _ => congrArg (_ * ·) (sum_congr rfl fun j _ => ?_)
  refine congrArg (· * _) ?_
  have hx := (program b t).factors i _ ((code b t).item_mem i j)
  generalize (code b t).item i j = z at hx ⊢
  rcases z with u|⟨k,l,a,c⟩
  · exact he u hx
  rw [slots,slots,gate,gate,matrix b t h he]

theorem restrict :
    differential b t f h =
      differential b t f (fun u => if Known b u then h u else 0) :=
  same b t f h (fun _ hu => (ite_eq_left hu).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover
end
