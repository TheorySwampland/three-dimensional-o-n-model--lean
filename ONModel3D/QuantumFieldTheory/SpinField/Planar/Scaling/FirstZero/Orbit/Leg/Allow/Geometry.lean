module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Allow

/-! Strict separation of the centers controls every sampling choice
once the mesh and the packet widths are small enough. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter NonGaussian QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage spot points packet_points smooth_spot Picks)
open Harmonic.Spatial (point)
open Pole (Admits)

variable {H B : ℝ} {d : ℕ} {X Y : List (Point 2)}

private theorem norm_bound (h : ∀ x ∈ X, H < ‖x‖) :
    ∀ᶠ a in Cloud.fine, ∀ p, Picks (points X a) p →
      ∀ i ∈ p, H ≤ ‖point a.2 i‖ := by
  have ht : ∀ᶠ a in Cloud.fine, ∀ x ∈ X, ∀ i ∈ (spot x a).support,
      H ≤ ‖point a.2 i‖ := by
    refine (eventually_all_finite X.finite_toSet).mpr fun x hx => ?_
    filter_upwards [(smooth_spot x).located _ (sub_pos.mpr (h x hx))]
      with a ha i hi
    have he := ha i hi
    rw [dist_comm] at he
    have hh := dist_triangle x (point a.2 i) 0
    rw [dist_zero_right,dist_zero_right] at hh
    linarith only [hh,he]
  filter_upwards [ht] with a ha p hp i hi
  obtain ⟨x,hx,hix⟩ := Pole.center hp hi
  exact ha x hx i hix

private theorem plain_bound (hA : Admits H B d X Y) :
    ∀ᶠ a in Cloud.fine, ∀ x ∈ X, ∀ y ∈ Y,
      ∀ i ∈ (spot x a).support, ∀ j ∈ (spot y a).support,
        B/4 ≤ dist (point a.2 i) (point a.2 j) := by
  refine (eventually_all_finite X.finite_toSet).mpr fun x hx =>
    (eventually_all_finite Y.finite_toSet).mpr fun y hy => ?_
  have hδ := half_pos (sub_pos.mpr (hA.plain x hx y hy))
  filter_upwards [(smooth_spot x).located _ hδ,
    (smooth_spot y).located _ hδ] with a hu hv i hi j hj
  have he := hu i hi
  rw [dist_comm] at he
  linarith only [he,hv j hj,dist_triangle4 x (point a.2 i) (point a.2 j) y]

theorem exterior (U : Tail) (hA : Admits H B d X Y) :
    ∀ᶠ a in (stage U : Filter Stage), Odd.Exterior a.2 H B d (points X a) (points Y a) := by
  apply Eventually.filter_mono (cluster_le U)
  filter_upwards [(packet_points X).prob,(packet_points Y).prob,norm_bound hA.left,norm_bound hA.right,plain_bound hA]
    with a h₁ h₂ hl hr he
  refine ⟨h₁,h₂,fun p q hP hN =>
    ⟨hA.pos,hA.large,?_,?_,hl p hP,hr q hN,?_⟩⟩
  · rw [hP.length_eq,points,List.length_map]
    exact hA.lengthX
  · rw [hN.length_eq,points,List.length_map]
    exact hA.lengthY
  · intro i hi j hj
    obtain ⟨x,hx,hix⟩ := Pole.center hP hi
    obtain ⟨y,hy,hjy⟩ := Pole.center hN hj
    exact he x hx y hy i hix j hjy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
