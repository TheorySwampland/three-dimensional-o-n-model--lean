module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote
import Mathlib.Tactic.Linarith

/-! Pick the first sphere of any nonempty chain. An exterior item is either separated from the unit ball or surrounds it, and the same decision holds for every sphere of the chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Remote

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (Clear Surround nodes mem_nodes nodes_join)
open Network.Flow.Room (Ratio Fragment triangle of_fit)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {O Y : Flow.Family} {u : ℝ}
    {g : Flow.Sphere} {n : ℕ} {a : Fin O.1}


theorem choose (hf : Fit F) (ho : Mark.Book.Remote F O) (hn : 0 < count O.2) :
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
    (hf : Fragment A B x y) (hc : Clear A B y) : Clear A B x := by
  rw [Clear,Surround,hf.same]
  rcases hc with hi|hi
  · exact Or.inl ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hf.last h.pos.le)).trans_lt hi)
  exact Or.inr (lt_of_lt_of_le hi hf.hole)

variable (hc : Room.Cut F.protect F.ratio.val O g n a) (ho : Mark.Book.Remote F O)
include hc

theorem surrounds (ht : Surround F.protect (O.2 a)) :
    radius g.1 + 1 < g.2.val := by
  obtain ⟨he,_,_,hw⟩ := hc.mark.bounds hc.ratio
  rw [Surround,he] at ht
  exact ht.trans_le (hw.trans (div_le_self g.2.property.le hc.ratio.one))

theorem far (ht : 1 + F.protect*(O.2 a).last F.ratio.val < radius (O.2 a).center) :
    1 + g.2.val < radius g.1 := by
  obtain ⟨he,_,hl,_⟩ := hc.mark.bounds hc.ratio
  rw [he] at ht
  exact (add_le_add le_rfl (hl.trans (le_mul_of_one_le_left
    ((O.2 a).last_pos hc.ratio.large.le).le hc.ratio.one))).trans_lt ht

include ho

theorem hit_iff : hit 0 g = true ↔ Surround F.protect (O.2 a) := by
  have hz : radius (0-g.1) = radius g.1 := by rw [radius_flip,sub_zero]
  rw [hit,decide_eq_true_eq,hz]
  refine ⟨fun hh => (ho.clear a).resolve_left (fun ha => ?_),fun hh => ?_⟩
  · linarith only [hh,far hc ha]
  linarith only [surrounds hc hh]

theorem dropped : Mark.Book.Remote F (unmark F.ratio.val F.ratio.property g O) := by
  have hp := hc.proper_drop ho.tuned
  refine ⟨hp.legal,hp.tuned,fun i => ?_⟩
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨j,_,_,hf,_⟩ := hc.left i
    simpa only [unmark,join,Fin.append_left] using inherit_clear hc.ratio hf (ho.clear j)
  | right i =>
    obtain ⟨j,_,_,hf,_⟩ := hc.right i
    simpa only [unmark,join,Fin.append_right] using inherit_clear hc.ratio hf (ho.clear j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Remote
end
