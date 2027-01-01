module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Radius
import Mathlib.Tactic.Linarith

/-! Pick the first sphere of any nonempty chain. An exterior item is either separated from the cleared ball or surrounds it, and the same decision holds for every sphere of the chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Clear

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Ratio Fragment triangle of_fit)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {O Y : Flow.Family} {u : ℝ}
    {g q : Flow.Sphere} {n : ℕ} {a : Fin O.1}


theorem choose (hf : Fit F) (ho : Room.ClearAt F O q) (hn : 0 < count O.2) :
    ∃ (a : Fin O.1) (g : Flow.Sphere), Room.Cut F.protect F.ratio.val O g 0 a := by
  have he : ∃ a : Fin O.1, 0 < (O.2 a).marks := by
    by_contra! h
    exact hn.ne' (Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (h i)))
  obtain ⟨a,ha⟩ := he
  refine ⟨a,(O.2 a).sphere F.ratio 0,of_fit hf,ho.legal,?_⟩
  generalize O.2 a = x at ha ⊢
  rcases x with x|⟨z,r,m⟩
  · exact False.elim (Nat.lt_irrefl 0 ha)
  exact ⟨r,m,rfl,Nat.zero_le _,rfl⟩

theorem inherit_clear {A B : ℝ} {x y : Item} (h : Ratio A B)
    (hf : Fragment A B x y) (hc : Room.Spared A B q y) : Room.Spared A B q x := by
  rw [Room.Spared,hf.same]
  rcases hc with hi|hi
  · exact Or.inl ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hf.last h.pos.le)).trans_lt hi)
  exact Or.inr (lt_of_lt_of_le hi hf.hole)

variable (hc : Room.Cut F.protect F.ratio.val O g n a) (ho : Room.ClearAt F O q)
include hc

theorem surrounds (ht : radius ((O.2 a).center-q.1) + q.2.val < (O.2 a).hole F.protect) :
    radius (g.1-q.1) + q.2.val < g.2.val := by
  obtain ⟨he,_,_,hw⟩ := hc.mark.bounds hc.ratio
  rw [he] at ht
  exact ht.trans_le (hw.trans (div_le_self g.2.property.le hc.ratio.one))

theorem far (ht : q.2.val + F.protect*(O.2 a).last F.ratio.val < radius ((O.2 a).center-q.1)) :
    q.2.val + g.2.val < radius (g.1-q.1) := by
  obtain ⟨he,_,hl,_⟩ := hc.mark.bounds hc.ratio
  rw [he] at ht
  exact (add_le_add le_rfl (hl.trans (le_mul_of_one_le_left
    ((O.2 a).last_pos hc.ratio.large.le).le hc.ratio.one))).trans_lt ht

include ho

theorem hit_iff : hit q.1 g = true ↔ radius ((O.2 a).center-q.1) + q.2.val < (O.2 a).hole F.protect := by
  have hz := radius_flip q.1 g.1
  rw [hit,decide_eq_true_eq,hz]
  refine ⟨fun hh => (ho.clear a).resolve_left (fun ha => ?_),fun hh => ?_⟩
  · linarith only [hh,far hc ha,(show 0 < q.2.val from q.2.property)]
  linarith only [surrounds hc hh,(show 0 < q.2.val from q.2.property)]

theorem hit_ball {y : Point 2} (hy : radius (y-q.1) < q.2.val) : hit y g = hit q.1 g := by
  simp only [hit]
  rcases ho.clear a with ha|ha
  · have hr := far hc ha
    have he : ¬ radius (y-g.1) < g.2.val := by
      linarith only [hr,hy,triangle g.1 y q.1,radius_flip g.1 y]
    have he' : ¬ radius (q.1-g.1) < g.2.val := by
      linarith only [hr,(show 0 < q.2.val from q.2.property),radius_flip g.1 q.1]
    rw [decide_eq_false he,decide_eq_false he']
  have hr := surrounds hc ha
  have he : radius (y-g.1) < g.2.val := by
    linarith only [hr,hy,triangle y q.1 g.1,radius_flip g.1 q.1]
  have he' : radius (q.1-g.1) < g.2.val := by
    linarith only [hr,(show 0 < q.2.val from q.2.property),radius_flip g.1 q.1]
  rw [decide_eq_true he,decide_eq_true he']

theorem dropped : Room.ClearAt F (unmark F.ratio.val F.ratio.property g O) q := by
  have hp := hc.proper_drop ho.tuned
  refine ⟨hp.legal,hp.tuned,ho.power,fun i => ?_⟩
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨j,_,_,hf,_⟩ := hc.left i
    simpa only [Room.Spared,unmark,join,Fin.append_left] using inherit_clear hc.ratio hf (ho.clear j)
  | right i =>
    obtain ⟨j,_,_,hf,_⟩ := hc.right i
    simpa only [Room.Spared,unmark,join,Fin.append_right] using inherit_clear hc.ratio hf (ho.clear j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Clear
end
