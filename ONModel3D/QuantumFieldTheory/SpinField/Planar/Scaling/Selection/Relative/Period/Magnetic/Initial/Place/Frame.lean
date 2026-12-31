module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Motion
import Mathlib.Tactic.Linarith

/-! A printed table has the same value after changing the common
affine frame and reordering its items. The inverse frame displays
a separated outer family as a legal remote socket. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place

open Network Network.Flow Finset
open Mark (Book Space Similar affine undo)
open Mark.Tree (nodes_join)
open Placement (shift place)
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] {F : Frame κ}
    {R : Family → J} {v w : Family}

def Valid (F : Frame κ) (v : Family) := Legal F.protect F.ratio.val v.2 ∧ F.Tuned v

def Invariant (F : Frame κ) (R : Family → J) : Prop :=
  ∀ q : Sphere, ∀ v w, Valid F v → Valid F w →
    (Mark.Tree.nodes v).image (act q) = Mark.Tree.nodes w → R v = R w

theorem invariant [Fintype κ] {b : Book κ} {L : Space J →ₗ[J] J}
    {D : Module.End J (κ → J)} (h : Fit F) (hs : Similar L)
    (hr : b.Printed L D F R) : Invariant F R := by
  intro q v w hv hw he
  have ha := (b.evaluates L D h hv.1).image (affine J q).toMonoidHom
    (R' := b.rule L D F.ratio (Mark.token J)) (injective q) (within q)
    (fun i _ => rule q b L D hs F.ratio i)
  rw [he] at ha
  have hu := ha.unique (b.evaluates L D h hw.1) h.one F.ratio_ge
  rw [b.state_eq L D hr hv.1 hv.2,b.state_eq L D hr hw.1 hw.2,← hs q]
  exact congrArg L hu

theorem undo_act (q : Sphere) (i : Item) : act (undo q) (act q i) = i := by
  have hc (x : Point 2) : q.2.val⁻¹ • (q.2.val • x + q.1) + -(q.2.val⁻¹ • q.1) = x := by
    rw [smul_add,inv_smul_smul₀ q.2.property.ne',add_neg_cancel_right]
  have ht (t : Spacing) : (undo q).2 * (q.2 * t) = t :=
    Subtype.ext (inv_mul_cancel_left₀ q.2.property.ne' _)
  rcases i with ⟨x,t,j⟩ | ⟨x,t,n⟩
  · exact congrArg Sum.inl (Prod.ext (hc x) (Prod.ext (ht t) rfl))
  exact congrArg Sum.inr (Prod.ext (hc x) (Prod.ext (ht t) rfl))

theorem act_undo (q : Sphere) (i : Item) : act q (act (undo q) i) = i := by
  simpa only [Mark.undo_undo] using undo_act (undo q) i

theorem restore (q : Sphere) (v : Family) :
    (Mark.Tree.nodes (place (undo q).1 (undo q).2 v)).image (act q) = Mark.Tree.nodes v := by
  rw [nodes,image_image]
  simp [Function.comp_def,act_undo]

def Clear (F : Frame κ) (q : Sphere) (x : Item) : Prop :=
  q.2.val + F.protect * x.last F.ratio.val < radius (x.center - q.1) ∨
    radius (x.center - q.1) + q.2.val < x.hole F.protect

theorem clear_inside {q : Sphere} (hs : radius q.1 + q.2.val ≤ 1)
    {x : Item} (hc : Mark.Tree.Clear F.protect F.ratio.val x) : Clear F q x := by
  rcases hc with hc|hc
  · left
    have ht := Current.Multiple.radius_triangle (x.center-q.1) q.1
    rw [sub_add_cancel] at ht
    linarith only [hs,hc,ht]
  right
  have ht := Current.Multiple.radius_triangle x.center (-q.1)
  have hn : radius (-q.1) = radius q.1 := by simpa using radius_flip 0 q.1
  rw [hn,← sub_eq_add_neg] at ht
  unfold Mark.Tree.Surround at hc
  linarith only [hs,hc,ht]

theorem clear_undo {q : Sphere} {x : Item} (hc : Clear F q x) :
    Mark.Tree.Clear F.protect F.ratio.val (act (undo q) x) := by
  have ht : radius (act (undo q) x).center = q.2.val⁻¹ * radius (x.center - q.1) := by
    rw [center]
    change radius (q.2.val⁻¹ • x.center + -(q.2.val⁻¹ • q.1)) = _
    rw [← sub_eq_add_neg,← smul_sub,Stress.Geometry.radius_smul (inv_pos.mpr q.2.property).le]
  rcases hc with hc|hc
  · left
    rw [last,ht]
    change 1 + F.protect * (q.2.val⁻¹ * x.last _) < _
    rw [mul_left_comm F.protect,lt_inv_mul_iff₀ q.2.property,mul_add,mul_one,
      mul_inv_cancel_left₀ q.2.property.ne']
    exact hc
  right
  rw [Mark.Tree.Surround,ht,act,Placement.hole_shift,Item.hole_scale]
  change _ < q.2.val⁻¹ * x.hole F.protect
  rw [lt_inv_mul_iff₀ q.2.property,mul_add,mul_one,mul_inv_cancel_left₀ q.2.property.ne']
  exact hc

theorem remote {q : Sphere} {k : ℤ} (hv : Valid F v) (hk : q.2.val = F.period^k)
    (hc : ∀ i, Clear F q (v.2 i)) :
    Book.Remote F (place (undo q).1 (undo q).2 v) := by
  have ht : (undo q).2.val = F.period^(-k) := by
    rw [zpow_neg,← hk]
    rfl
  exact ⟨Placement.legal_place _ _ hv.1,Placement.tuned_place _ _ ht hv.2,fun i =>
    clear_undo (hc i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place
end
