module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Seam.Index

/-! Cut the native segment at any depth. Its suffix keeps the original
layer numbers, screen radii and pole, independent of the input branch. -/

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

def suffix (l : ℕ) : ℕ → (X₀ → X₀)
  | 0 => id
  | n+1 => (P₀) (l+n) ∘ suffix l n

theorem segment_append (x : X₀) (l n : ℕ) :
    (S₀) x (l+n) = suffix b D C L H w z q B k e l n ((S₀) x l) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,Stitch.segment,suffix,Function.comp_apply,ih]

theorem segment_cut (x : X₀) (l n : ℕ) (hl : l < n) :
    (S₀) x n = suffix b D C L H w z q B k e (l+1) (n-(l+1))
      ((P₀) l ((S₀) x l)) := by
  have h := segment_append b D C L H w z q B k e x (l+1) (n-(l+1))
  rw [Nat.add_sub_of_le hl] at h
  exact h

theorem suffix_path (l n : ℕ) (h : ∀ j < n, s ≠ e (l+j)) :
    Tree.Path J s d (suffix b D C L H w z q B k e l n) := by
  induction n with
  | zero => exact Tree.Path.identity
  | succ n ih =>
    rw [suffix]
    exact (Tree.Path.wall ((T₀) (l+n)) (k (l+n)) (h n (Nat.lt_succ_self _))).comp
      (ih fun j hj => h j (Nat.lt_succ_of_lt hj))

theorem segment_path (n : ℕ) (h : ∀ j < n, s ≠ e j) :
    Tree.Path J s d (fun x => (S₀) x n) := by
  induction n with
  | zero => exact Tree.Path.identity
  | succ n ih =>
    exact (Tree.Path.wall ((T₀) n) (k n) (h n (Nat.lt_succ_self _))).comp
      (ih fun j hj => h j (Nat.lt_succ_of_lt hj))

end Marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
