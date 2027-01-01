module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Nodes

/-! Ordinary remote exteriors remain ordinary after recentering at an interior slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}


open QFTInfra.Foundation (radius)
open Network.Flow.Mark (undo)
open Mark.Book (Remote)
open Initial.Place (act)
open Short.Free (placed)
open Placement (place)

variable {g : Sphere} {O : Family}

theorem back_remote (hO : Remote F O) (hg : radius g.1 + g.2.val ≤ 1)
    (hp : ∃ p : ℤ, g.2.val = F.period^p) :
    Remote F (place (undo g).1 (undo g).2 O) := by
  obtain ⟨p,hp⟩ := hp
  exact Initial.Place.remote ⟨hO.legal,hO.tuned⟩ hp
    (fun i => Initial.Place.clear_inside hg (hO.clear i))

theorem plain_placed (h : Plain O) (g : Sphere) : placed g O = place g.1 g.2 O := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  have hm := h i
  change Sum.inl (Mark.placeLeg g (O.2 i).pin) = act g (O.2 i)
  cases hi : O.2 i with
  | inl x =>
    change Sum.inl (g.1 + g.2.val • x.1,g.2*x.2.1,x.2.2) = _
    rw [add_comm]
    rfl
  | inr x =>
    rw [hi] at hm
    exact (Nat.succ_ne_zero _ hm).elim

theorem back_again (h : Plain O) (g : Sphere) :
    placed g (place (undo g).1 (undo g).2 O) = O := by
  have he : Plain (place (undo g).1 (undo g).2 O) := by
    rw [← plain_placed h]
    exact fun _ => rfl
  rw [plain_placed he]
  exact Sigma.ext rfl (heq_of_eq (funext fun i => Initial.Place.act_undo g (O.2 i)))

theorem away (hA : 1 ≤ F.protect) (hO : Remote F O) (h : Plain O) (i : Fin O.1) :
    1 < radius (O.2 i).center := by
  have h₁ := hO.clear i
  have h₂ := Mark.Tree.plain_clear F.protect h _ (Mark.Tree.mem_nodes.mpr ⟨i,rfl⟩)
  exact (lt_add_of_pos_right _ (mul_pos (zero_lt_one.trans_le hA)
    (Item.last_pos F.ratio_ge _))).trans (h₁.resolve_right h₂)

theorem back_exterior (hA : 1 ≤ F.protect) (hO : Remote F O) (ho : Mark.Exterior O)
    (hg : radius g.1 + g.2.val ≤ 1) (hp : ∃ p : ℤ, g.2.val = F.period^p) :
    Mark.Exterior (place (undo g).1 (undo g).2 O) := by
  have he : Plain (place (undo g).1 (undo g).2 O) := by
    rw [← plain_placed ho.1]
    exact fun _ => rfl
  refine ⟨he,?_,?_⟩
  · intro i j hij
    change (act (undo g) (O.2 i)).center = (act (undo g) (O.2 j)).center at hij
    rw [Initial.Place.center,Initial.Place.center] at hij
    exact ho.2.1 (smul_right_injective _ (undo g).2.property.ne' (add_right_cancel hij))
  intro i hi
  have h₁ := away hA (back_remote hO hg hp) he i
  rw [hi] at h₁
  simp [radius] at h₁
  exact zero_lt_one.not_ge h₁.le

theorem single_inside (hq : q < 1/2) (L : Layout F q q 1) :
    radius (L.center 0) + (L.scale 0).val ≤ 1 := by
  have h₁ := Current.Multiple.radius_le_norm (L.center 0)
  have h₂ := mul_le_mul_of_nonneg_right (L.small 0) (show 0 ≤ 1-2*q by linarith only [hq])
  linarith only [h₁,h₂,L.inside 0]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
