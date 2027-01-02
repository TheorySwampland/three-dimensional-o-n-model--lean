module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Seam.Segment

/-! Propagate an inactive target label across a native segment and all
other sites. Only the actual side bits of the foreign chain are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Finset Network Network.Flow
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch.Cut (Packed OpenAt)
open Network.Flow.Mark (Book Space token)
open Network.Flow.Room (markSet mem_markSet pair_mark of_fit)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree (Branch Template)
open Letter.Period.Magnetic.Insertion.Tree.Route (Quiet)
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Marked

variable {κ : Type}


open Letter.Period.Magnetic.Insertion.Tree (Wall)
variable {J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (D : Module.End J (κ → J)) (C : Matrix κ κ J)
    (L H : Space J →ₗ[J] J)

local notation "X₀" => Branch (Space J) Sphere

variable (w z : Atlas.Space) (q : Sphere) (B : Spacing) (k : ℕ → Bool) (e : ℕ → Sphere)
    {s : Sphere} {d : Bool} {x : Branch (Space J) Sphere} {n : ℕ}

local notation "T₀" => fun i => Stitch.screen b D L H C z w (Book.sphere B q i)
local notation "P₀" => fun i => Wall.pass (Template.wall ((T₀) i)) (k i) (e i)
local notation "S₀" => Stitch.segment b D C L H w z q B k e

omit [Fintype κ] [Algebra ℝ J] in
theorem quiet_wall (t : Wall (Space J)) {i : Sphere} {r : Bool}
    (hx : Quiet s d x) (hi : s ≠ i) (hd : d = true → r = false) :
    Quiet s d (t.pass r i x) := by
  obtain ⟨h₁,h₂⟩ := t.prior r hi x
  refine ⟨?_,?_,fun hk => ?_⟩
  · rw [h₁,hx.1]
    simp [Wall.across]
  · rw [h₂,hx.1,hx.2.1]
    simp [Wall.carry]
  rw [hd hk]
  exact t.outside _ (hx.2.2 hk)

theorem quiet_segment (hx : Quiet s d x)
    (h : ∀ j < n, s ≠ e j ∧ (d = true → k j = false)) :
    Quiet s d ((S₀) x n) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    have hh := h n (Nat.lt_succ_self _)
    exact quiet_wall _ (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) hh.1 hh.2

theorem path_site (F : Frame κ) (Y : Atlas.Space) (t : Item)
    (h : ∀ j < t.marks, s ≠ e j) :
    Tree.Path J s d (Stitch.site b D C L H F w Y z e t) := by
  cases t with
  | inl a =>
    exact Tree.Path.left (y := Branch.leaf (token J (Mixed.leg z w a)))
      (fun _ => Branch.leaf_outside _) rfl rfl
  | inr a =>
    exact segment_path b D C L H w z (a.1,a.2.1) F.ratio _ e (a.2.2+1) h

theorem quiet_site (F : Frame κ) (Y : Atlas.Space) (t : Item)
    (hx : Quiet s d x) (h : ∀ j < t.marks,
      s ≠ e j ∧ (d = true → Stitch.nativeSide z Y F.ratio t.seat j = false)) :
    Quiet s d (Stitch.site b D C L H F w Y z e t x) := by
  cases t with
  | inl a => exact (Tree.Route.leaf_quiet _).mul hx
  | inr a =>
    exact quiet_segment b D C L H w z (a.1,a.2.1) F.ratio _ e hx h

end Marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
