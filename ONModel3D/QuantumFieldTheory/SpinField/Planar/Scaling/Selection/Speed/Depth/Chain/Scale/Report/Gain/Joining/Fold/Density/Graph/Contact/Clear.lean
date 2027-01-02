module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Plain

/-! An empty interior returns the full exterior. With no enclosing marks the same reader multiplies by the ordinary word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

open Flow.Mark.Tree (nodes mem_nodes)
open Reconcile.Dynamic (state rule evaluates)
open Letter.Period.Magnetic.Insertion.Tree (encloses)
open Room (ClearAt)

variable [Fintype κ] (b : Book κ) (L : Space J →ₗ[J] J)
    (G : Sphere → Matrix κ κ J)
    {F} {O : Flow.Family} {g : Sphere} (hf : Fit F) (hc : ClearAt F O g)

theorem reader_one : reader b L G hf hc 1 = L (state b L G F O) := by
  have ho := evaluates b L G hf hc.legal
  have he : Flow.Mark.Tree.Encloses F.protect F.ratio.val (nodes O)
      (surrounds F g) (rule b L G F.ratio) 1 (state b L G F O) := by
    refine ⟨_,ho.congr ?_,?_⟩
    · intro i _ x
      simp only [Flow.Mark.Tree.plug,Flow.Mark.Tree.insertAt,ite_self,mul_one]
    simp only [Flow.Mark.Tree.insertAt,ite_self,mul_one]
  rw [reader_apply,he.unique (encloses _ hf.one F.ratio_ge _ _) hf.one F.ratio_ge]

theorem reader_plain (hp : Plain O) (x : Space J) :
    reader b L G hf hc x = L (Flow.Mark.word J O * x) := by
  have ho := Flow.Mark.Tree.evaluates_plain (R := rule b L G F.ratio)
    hf.one F.ratio_ge hp hc.legal (fun i => by rw [rule,mul_one])
  have hh (i) (hi : i ∈ nodes O) : ¬surrounds F g i := by
    obtain ⟨z,rfl⟩ := Flow.Mark.Tree.plain_nodes hp hi
    exact (add_nonneg (Real.sqrt_nonneg _) g.2.property.le).not_gt
  rw [reader_apply]
  exact congrArg L ((encloses _ hf.one F.ratio_ge _ _).unique (ho.clear hh x) hf.one F.ratio_ge)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
