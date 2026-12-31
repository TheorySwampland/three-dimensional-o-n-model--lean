module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The nearest-site clearance provides a remote socket after
returning to the frame of one occupied site. This includes every
other local diagram and all old enclosing marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place

open Network Network.Flow Finset
open Mark.Tree (nodes_join nodes_scale mem_nodes)
open Mark.Book (Remote)
open Placement (place stack)
open Slot (Local Room scale shrinkBy)
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {n : ℕ}

structure Open (S : Placement.Layout F u u n) (i : Fin n) : Prop where
  inside : ‖S.center i‖ + (S.scale i).val ≤ u
  apart : ∀ j, i ≠ j →
    (S.scale i).val + (S.scale j).val * u ≤ ‖S.center i - S.center j‖

theorem opened {m : ℕ} {r R : ℝ} {D : Report.Grading F m}
    (H : Report.Region D u u r R) (hR : 1 ≤ R)
    (s : Finset (Packing.Grid m)) (hs : s ⊆ Report.zone m r)
    (grow : Fin s.card → Bool) (i : Fin s.card)
    (hn : D.select s (Report.site s i) (grow i) ≠ 0) :
    Open (H.layout s hs grow) i := by
  have hi := (Report.Region.scale s grow D i).property
  refine ⟨(add_le_add le_rfl (le_mul_of_one_le_right hi.le hR)).trans (H.boundary s hs grow i),?_⟩
  intro j hij
  exact (add_le_add (le_mul_of_one_le_left hi.le hR) le_rfl).trans
    (H.clearance s grow hij hn)

variable {S : Placement.Layout F u u n} {i : Fin n}
    (hc : Open S i) (h : Room F u η γ) (x : Fin n → Local F u) (m : ℕ)

theorem frame_period (S : Placement.Layout F u u n) (i : Fin n) (m : ℕ) :
    ∃ k : ℤ, (frame S i m).2.val = F.period^k := by
  obtain ⟨p,hp⟩ := S.period i
  refine ⟨-((F.long*m:ℕ):ℤ) + p,?_⟩
  change (scale F m).val * (S.scale i).val = _
  rw [hp,Slot.scale_lattice,zpow_add₀ F.period_pos.ne']

include hc

theorem frame_small (hu : u < 1/2) :
    radius (frame S i m).1 + (frame S i m).2.val ≤ 1 := by
  change radius ((scale F m).val • S.center i) + (scale F m).val * (S.scale i).val ≤ 1
  rw [Stress.Geometry.radius_smul (scale F m).property.le,← mul_add]
  refine (mul_le_of_le_one_left (add_nonneg (Current.Multiple.radius_nonneg _)
    (S.scale i).property.le) (Slot.scale_le_one F m)).trans ?_
  refine (add_le_add (Current.Multiple.radius_le_norm _) le_rfl).trans ?_
  have hi : ‖S.center i‖ + (S.scale i).val ≤ u := hc.inside
  have hs : 0 < (S.scale i).val := (S.scale i).property
  linarith only [hi,hu,hs]

theorem clear_other {a : Item} (ha : a ∈ Mark.Tree.nodes (S.assemble (omitAt x i)).val) :
    Clear F (frame S i m) (a.scale (scale F m)) := by
  obtain ⟨j,hj,hj'⟩ := (omitted S x i a).mp ha
  obtain ⟨l,hl⟩ := mem_nodes.mp hj'
  have ht := Placement.inside_place (x j).property (S.center j) (S.scale j) l
  change ‖((S.families x j).2 l).center - S.center j‖ +
    F.protect * ((S.families x j).2 l).last F.ratio.val < _ at ht
  rw [hl] at ht
  have hf : (S.scale i).val + F.protect * a.last F.ratio.val < ‖a.center - S.center i‖ := by
    have hb := norm_sub_le (S.center i-a.center) (S.center j-a.center)
    rw [sub_sub_sub_cancel_right,norm_sub_rev (S.center i) a.center,norm_sub_rev (S.center j) a.center] at hb
    linarith only [hb,ht,hc.apart j (Ne.symm hj)]
  left
  refine lt_of_lt_of_le ?_ (Current.Multiple.norm_le_radius _)
  change (scale F m).val * (S.scale i).val + F.protect * _ <
    ‖(a.scale (scale F m)).center - (scale F m).val • S.center i‖
  rw [Item.last_scale,Item.center_scale,← smul_sub,norm_smul_of_nonneg (scale F m).property.le,
    mul_left_comm F.protect,← mul_add]
  exact mul_lt_mul_of_pos_left hf (scale F m).property

def socket (S : Placement.Layout F u u n) (x : Fin n → Local F u)
    (i : Fin n) (m : ℕ) (O : Family) :=
  place (Mark.undo (frame S i m)).1 (Mark.undo (frame S i m)).2 (rest S x i m O)

include h in
theorem socket_remote {O : Family} (hO : Remote F O) : Remote F (socket S x i m O) := by
  have hv := (Window.reduced h m (S.assemble (omitAt x i))).property
  have hw : Valid F (rest S x i m O) :=
    ⟨hO.join h.fit h.upper hv,Slot.tuned_join F hO.tuned hv.2.1⟩
  obtain ⟨k,hk⟩ := frame_period S i m
  refine remote hw hk (fun j => ?_)
  have hm : (rest S x i m O).2 j ∈ Mark.Tree.nodes (rest S x i m O) :=
    mem_nodes.mpr ⟨j,rfl⟩
  generalize (rest S x i m O).2 j = b at hm ⊢
  rw [rest,nodes_join,nodes_scale,mem_union] at hm
  rcases hm with hm|hm
  · obtain ⟨l,hl⟩ := mem_nodes.mp hm
    rw [← hl]
    exact clear_inside (frame_small hc m h.upper) (hO.clear l)
  obtain ⟨a,ha,he⟩ := mem_image.mp hm
  rw [← he]
  exact clear_other hc x m ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place
end
