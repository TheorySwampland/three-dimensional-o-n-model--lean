module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Opening

/-! The actual leg substitution can identify two different formal endpoints. Equality under this substitution is preserved by every wall and through every enclosing branch. -/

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

open Reconcile.Dynamic (rule)
open Flow.Mark.Tree (nodes children mem_children product branch_induction plug insertAt)
open Letter.Period.Magnetic.Insertion.Tree (states solves enclose forest)
open Room (ClearAt)

variable [Fintype κ] (b : Book κ) {L : Space J →ₗ[J] J}
    (G : Sphere → Matrix κ κ J) {Y : Type} [CommRing Y] [Algebra J Y]
    (p : Space J →ₐ[J] Y)
    (hp : ∀ x y, p x = p y → L x = L y)

include hp

theorem packet_project (g : Sphere) (n : ℕ) {x y : Space J} (h : p x = p y) :
    p (packet b L G F.ratio g x n) = p (packet b L G F.ratio g y n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [packet,packet,Reconcile.Dynamic.erase,Reconcile.Dynamic.erase,map_sub,map_sub,ih]
    refine congrArg (_ - ·) (congrArg p (sum_congr rfl fun i _ => ?_))
    refine congrArg (· • _) (sum_congr rfl fun j _ => congrArg (_ * ·) (hp _ _ ?_))
    rw [map_mul,map_mul,ih]

theorem rule_project (i : Item) {x y : Space J} (h : p x = p y) :
    p (rule b L G F.ratio i x) = p (rule b L G F.ratio i y) := by
  rcases i with i|⟨z,t,n⟩
  · rw [rule,rule,map_mul,map_mul,h]
  exact packet_project F b G p hp (z,t) (n+1) h

variable {F} {O : Flow.Family} {g : Sphere} (hf : Fit F) (hc : ClearAt F O g)

set_option maxHeartbeats 1200000 in
theorem reader_project {x y : Space J} (h : p x = p y) :
    reader b L G hf hc x = reader b L G hf hc y := by
  let s := nodes O
  let r := rule b L G F.ratio
  let C := surrounds F g
  let u := fun z => states (plug F.protect F.ratio.val s C r z) F.protect F.ratio.val s
  have hi (q) : p (insertAt F.protect F.ratio.val s C x q) =
      p (insertAt F.protect F.ratio.val s C y q) := by
    unfold insertAt
    split
    · exact h
    · rfl
  have hs : ∀ i ∈ s, p (u x i) = p (u y i) := by
    refine branch_induction hf.one F.ratio_ge fun i hit ih => ?_
    have he (z) : u z i =
        r i (product F.protect F.ratio.val s (u z) (some i) *
          insertAt F.protect F.ratio.val s C z (some i)) :=
      solves (plug F.protect F.ratio.val s C r z) hf.one F.ratio_ge i hit
    rw [he,he]
    apply rule_project F b G p hp
    rw [map_mul,map_mul,hi,product,product,map_prod,map_prod]
    exact congrArg (· * _) (prod_congr rfl ih)
  rw [reader_apply,reader_apply]
  apply hp
  rw [enclose,enclose,map_mul,map_mul,hi,forest,forest,product,product,map_prod,map_prod]
  exact congrArg (· * _) (prod_congr rfl fun i hit => hs i (mem_children.mp hit).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
