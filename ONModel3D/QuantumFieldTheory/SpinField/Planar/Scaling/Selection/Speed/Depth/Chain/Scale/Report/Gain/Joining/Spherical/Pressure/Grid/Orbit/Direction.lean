module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Remap

/-! For one supported input, reflecting the physical reassignment switches
the two placements. Both the storage price and the anchor location agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Spherical.Projection.Carrier
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

local notation "W₀" => Carrier.Common E
local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
open Reference Translation.Vacuum
open Reflected (reflect)
local notation "Φ" => (Reflected.change (E := E) Reflected.action)

variable {s : Step M E U n b ha k c D B p δ R Z H L C}
    {i : Finset (Cell (n*b))}
attribute [local irreducible] Geometry.source Cost.Stage.dispatch
theorem keep_image (a : Anchor (n*b)) (hb : 0 < b) (hs : ¬ 8*i.card ≤ b) :
    seat a hb {.inl i} = i.image (Cell.parent hb) :=
  (Cost.alone_route hb a i).resolve_right fun h => hs h.choose_spec.2.1

theorem target_mirror (a : Bool → Anchor (n*b)) (hp : Paired a) (e : Bool)
    (hb : 0 < b) (hi : i.Nonempty) :
    seat (a (!e)) hb {.inl (mirror i)} = mirror (seat (a e) hb {.inl i}) := by
  by_cases h : 8*i.card ≤ b
  · exact target_small a hp e hb hi h
  rw [keep_image _ _ h,keep_image _ _ (show ¬ 8*(mirror i).card ≤ b by
    rwa [mirror_card]),mirror_parent]

theorem target_live (w : Stage M E U n b ha c D B) (hi : i ∈ active (n*b) A ha) :
    w.target {.inl i} ∈ active n A ha :=
  mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
    (seat_move w.anchor w.positive _).connected w.width ((by decide : 3 ≤ 4).trans w.scale)
      w.threshold (Terms.lone hi)⟩

structure Mirrored (s : Step M E U n b ha k c D B p δ R Z H L C) : Prop where
  anchors : Paired s.a
  empty : Reflected.change Reflected.action s.m.empty = s.m.empty
  read : ∀ i z, s.m.read (mirror i) (Reflected.change Reflected.action z) = s.m.read i z
  packet : ∀ j z, Reflected.change Reflected.action (enter s.w.S (s.w.P j) (place z)) =
    enter s.w.S (s.w.P (mirror j)) (place (reflect z))
  point : ∀ i z, Reflected.change Reflected.action (s.w.point i z) =
    s.w.point i.mirror (Reflected.change Reflected.action z)


private def repriced (M : Model F) (hs : 0 < 1/((n*b:ℕ):ℝ))
    (i : Finset (Cell (n*b))) (z : W₀) :=
  Convolution.reprice M hs ρ
    (Reflected.project M Cell.center σ i (Spherical.Projection.Carrier.total z))

private theorem repriced_mirror (M : Model F) (hs : 0 < 1/((n*b:ℕ):ℝ))
    (i : Finset (Cell (n*b))) (z : W₀) :
    repriced M hs (mirror i) (Φ z) = reflect (repriced M hs i z) := by
  rw [repriced,repriced,Reflected.change_total,Convolution.reflect_reprice]
  exact congrArg (Convolution.reprice M hs ρ) (Reflected.project_reflect M σ i _)

private theorem nonpoint (w : Stage M E U n b ha c D B)
    (hi : (contact (n*b) A ha).Connected i) (hh : i.card ≠ 1)
    (hs : 0 < 1/((n*b:ℕ):ℝ)) (z : W₀) :
    w.aloneOp i z = enter w.S (w.P (w.target {.inl i})) (place (repriced M hs i z)) := by
  rw [Cost.Stage.aloneOp,dite_eq_left hi,ite_eq_right hh]
  exact Convolution.assign_total w.width w.scale w.threshold w.room w.S _
    (Cost.alone_route w.positive w.anchor i) hi hs z

namespace Mirrored

variable (h : Mirrored s)
include h

theorem target (e : Bool) (hi : i.Nonempty) :
    (Draw.stage s.w s.a (!e)).target {.inl (mirror i)} =
      mirror ((Draw.stage s.w s.a e).target {.inl i}) :=
  target_mirror s.a h.anchors e s.w.positive hi

theorem center (i : Finset (Cell (n*b))) (z : W₀) :
    Φ (Terms.centered s.m i z) = Terms.centered s.m (mirror i) (Φ z) := by
  simp only [Terms.centered,Carrier.scale,_root_.smul_apply,_root_.sub_apply,
    ContinuousLinearMap.smulRight_apply,s.take,one_apply_eq_self,h.read,map_smul,map_sub,
    h.empty,mirror_card]

theorem alone (e : Bool) (hi : i ∈ active (n*b) A ha) (z : W₀) :
    Φ ((Draw.stage s.w s.a e).aloneOp i z) =
      (Draw.stage s.w s.a (!e)).aloneOp (mirror i) (Φ z) := by
  by_cases hh : i.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp hh
    rw [mirror_singleton,Cost.Stage.point_eq,Cost.Stage.point_eq]
    exact h.point x z
  have hc := active_connected _ hi
  have hd := active_connected _ (mirror_live hi)
  have h' : (mirror i).card ≠ 1 := by rwa [mirror_card]
  have hs : 0 < σ := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos s.w.width s.w.positive))
  rw [nonpoint _ hc hh hs,nonpoint _ hd h' hs,h.target e hc.1,
    repriced_mirror M hs i z]
  exact h.packet _ (repriced M hs i z)

theorem operator (e : Bool) (hi : i ∈ active (n*b) A ha) (z : W₀) :
    Φ (Terms.operator (Draw.stage s.w s.a e) s.m i z) =
      Terms.operator (Draw.stage s.w s.a (!e)) s.m (mirror i) (Φ z) := by
  simp only [Terms.operator,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    h.target e (active_connected _ hi).1,map_smul,mirror_card,h.alone e hi,h.center]

end Mirrored

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
