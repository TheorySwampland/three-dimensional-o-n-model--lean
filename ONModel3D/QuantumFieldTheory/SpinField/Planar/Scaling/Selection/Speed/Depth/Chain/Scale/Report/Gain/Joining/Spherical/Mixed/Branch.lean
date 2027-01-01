module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Actual

/-! Reconstruct each branch using its original index. The
program has the same branch shape on every change of label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word Network

namespace Graph

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (g : Graph) (w : Atlas.Space) (b : Book κ) (L : Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (F : Frame κ)
local notation "σ" => form (kinds (g.place w))
local notation "p" => Tree.data (g.place w)

def index (i : Diagram.Branch (σ)) : Fin g.word.1 :=
  owner (kinds (g.place w)) (Diagram.first i)

theorem native (i : Diagram.Branch (σ)) :
    Tree.item (g.initial w) i = g.word.2 (g.index w i) := by
  have he (j) : (g.word.2 j).marks = kinds (g.place w) j := (marks _ _ _).symm
  cases i with
  | inl i =>
    let j := pick (Network.Flow.single (kinds (g.place w))) i
    have hm := (he j).trans (pick_single _ i)
    change Sum.inl (g.word.2 j).pin = (g.word.2 j : Item)
    cases ht : g.word.2 j with
    | inl => rfl
    | inr => rw [ht] at hm; exact (Nat.succ_ne_zero _ hm).elim
  | inr i =>
    let j := pick (chained (kinds (g.place w))) i
    have hm := pick_chained (kinds (g.place w)) i
    change Sum.inr ((g.word.2 j).seat.1,(g.word.2 j).seat.2,kinds (g.place w) j - 1) =
      (g.word.2 j : Item)
    rw [← he j]
    cases ht : g.word.2 j with
    | inl => exact (hm ((he j).symm.trans ((congrArg Item.marks ht).trans rfl))).elim
    | inr => rfl

theorem placed (i : Diagram.Branch (σ)) :
    Tree.item (p) i = (g.place w).2 (g.index w i) := Tree.item_draw _ _

def branch (i : Diagram.Branch (σ)) : Space J :=
  Source.value L (token J ∘ g.tag w b F.ratio) (Book.key D)
    ((b.scheme (σ)).branch F.protect F.ratio.val (p) i)

def below (i : Diagram.Chain (σ)) :=
  Diagram.Forest.children F.protect F.ratio.val (p) univ (some (.inr i))

def input (i : Diagram.Chain (σ)) : Space J :=
  ∏ j ∈ g.below w F i, g.branch w b L D F j

theorem original :
    g.state w b L D F =
      ∏ i ∈ Diagram.Forest.roots F.protect F.ratio.val (p) univ, g.branch w b L D F i := by
  rw [state,Book.code,Cut.Scheme.program,Source.merge]
  rfl

theorem branch_leg (h : Fit F) (i : Diagram.Leg (σ)) :
    g.branch w b L D F (.inl i) = token J ((p).1 i) := by
  rw [branch,congrFun ((b.scheme _).branch_eq (one_lt_two.trans_le (Book.bound h))
    h.ratio (p)) (.inl i),Cut.Scheme.step,Source.word,Multiset.map_singleton,
    Multiset.prod_singleton]
  rfl

theorem branch_chain (h : Fit F) (i : Diagram.Chain (σ)) :
    g.branch w b L D F (.inr i) =
      chain b L D F.ratio w (g.patch w i) ((g.initial w).2 i)
        (g.input w b L D F i) ((σ).2.2 i+1) := by
  rw [branch,congrFun ((b.scheme _).branch_eq (one_lt_two.trans_le (Book.bound h))
    h.ratio (p)) (.inr i),Cut.Scheme.step,tag,wall,Source.merge]
  rfl

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
