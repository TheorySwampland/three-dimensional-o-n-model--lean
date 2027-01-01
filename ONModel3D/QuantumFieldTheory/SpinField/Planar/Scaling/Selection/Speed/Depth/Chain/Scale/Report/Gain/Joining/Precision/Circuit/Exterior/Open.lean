module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Socket

/-! A vacant unit neighbourhood inside a registered support gives a remote physical socket. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Room Mass scale)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y : Finset Site} {O : Family}
open Function (update update_of_ne update_self)
open QFTInfra.Foundation (Point)
variable {n : ℕ} {P : Fin n → Finset Site}
    (L : Layout F u v r s P Y) (x : ∀ i, Fiber F u r (P i)) (i : Fin n)

structure Open : Prop where
  inside : ∃ y ∈ Y, ‖L.center i - s • embed y‖ + (L.scale i).val < v
  apart : ∀ j, j ≠ i → ∀ z ∈ P j, (L.scale i).val + (L.scale j).val*u ≤
    ‖L.center i - L.atSite j z‖

theorem socket_remote (hA : 1 ≤ F.protect) (hO : Separation F v s Y O) (ho : Open L i) :
    Mark.Book.Remote F (socket L x i O) := by
  obtain ⟨k,hk⟩ := L.period i
  have hv : Valid F (others L x i O) := hO.join hA _
  refine Initial.Place.remote (q := frame L i) hv hk ?_
  intro j
  rcases (mem_others L x i _).mp (mem_nodes.mpr ⟨j,rfl⟩) with hj|⟨l,hl,hj⟩
  · obtain ⟨d,hd⟩ := mem_nodes.mp hj
    obtain ⟨y,hy,he⟩ := ho.inside
    rw [← hd]
    exact hO.clear hy he d
  have h₀ : (others L x i O).2 j ∈ nodes (L.family x l) := by
    change _ ∈ nodes (Placement.place (frame L l).1 (frame L l).2 (x l).val)
    rw [Initial.Place.nodes (frame L l)]
    exact hj
  obtain ⟨k,hk⟩ := mem_nodes.mp h₀
  rw [← hk]
  left
  refine lt_of_lt_of_le ?_ (Current.Multiple.norm_le_radius _)
  obtain ⟨z,hz,he⟩ := L.leg x l k
  have hh := dist_triangle (L.center i) ((L.family x l).2 k).center (L.atSite l z)
  rw [dist_comm (L.center i) ((L.family x l).2 k).center] at hh
  simp only [dist_eq_norm] at hh
  change (L.scale i).val + F.protect * ((L.family x l).2 k).last F.ratio.val <
    ‖((L.family x l).2 k).center - L.center i‖
  linarith only [hh,he,ho.apart l hl z hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
