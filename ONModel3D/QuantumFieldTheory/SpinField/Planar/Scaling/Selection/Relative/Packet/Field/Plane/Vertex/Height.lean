module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Shared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Average.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Iteration.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Positive.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Linarith

/-! Compare the distance from a pole above the reflection plane
with the normal and tangential lengths of a site on the lower side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Collision (norm_le_radius)

def peak (t : ℕ) : Point 2 := Pi.single 0 ((t:ℝ)+1/2)

def spot (t : ℕ) (j : ℤ) (y : Tangent) := peak t - embed (site j y)

theorem lateral (y : Tangent) : ‖y‖ ≤ radius (embed (site 0 y)) := by
  refine le_trans ?_ (norm_le_radius _)
  rw [embed_norm,site_norm]
  exact le_max_right _ _

private theorem normal (t : ℕ) {j : ℤ} (hj : j ≤ 0) (y : Tangent) :
    (t:ℝ) + 1/2 + ‖j‖ ≤ radius (spot t j y) := by
  have h := (norm_le_pi_norm (spot t j y) 0).trans (norm_le_radius _)
  rw [Real.norm_eq_abs] at h
  have he : spot t j y 0 = (t:ℝ) + 1/2 - j := by
    rw [spot,Pi.sub_apply,peak,Pi.single_eq_same]
    exact rfl
  rw [he] at h
  rw [Int.norm_eq_abs,abs_of_nonpos (show (j:ℝ) ≤ 0 by exact_mod_cast hj)]
  rw [← sub_eq_add_neg]
  exact (le_abs_self _).trans h

theorem height (t : ℕ) {j : ℤ} (hj : j ≤ 0) (y : Tangent) :
    (t:ℝ) ≤ radius (spot t j y) := by
  linarith only [normal t hj y,norm_nonneg j]

theorem lower_distance (t : ℕ) {j : ℤ} (hj : j ≤ 0) (y : Tangent) :
    ((t:ℝ) + ‖j‖ + ‖y‖) / 2 ≤ radius (spot t j y) := by
  have hy : ‖y‖ ≤ radius (spot t j y) := by
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (norm_le_radius _))).mpr fun i => ?_
    have he : spot t j y i.succ = -(y i : ℝ) := by
      change peak t i.succ - (site j y i.succ : ℝ) = _
      simp [peak]
    simpa only [he,norm_neg,Int.norm_eq_abs,Real.norm_eq_abs] using
      (norm_le_pi_norm (spot t j y) i.succ).trans (norm_le_radius _)
  linarith only [normal t hj y,hy]

theorem upper_distance {t : ℕ} (ht : 1 ≤ t) {j : ℤ} (_hj : j ≤ 0) (y : Tangent) :
    radius (spot t j y) ≤ 4 * ((t:ℝ) + ‖j‖ + ‖y‖) := by
  have hb := norm_sub_le (peak t) (embed (site j y))
  rw [peak,Pi.norm_single,Real.norm_of_nonneg (by positivity),embed_norm,site_norm] at hb
  have hm := max_le (le_add_of_nonneg_right (norm_nonneg y) : ‖j‖ ≤ ‖j‖ + ‖y‖)
    (le_add_of_nonneg_left (norm_nonneg j))
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  refine (Collision.Ring.radius_le_two_norm _).trans ?_
  unfold spot peak
  linarith only [hb,hm,ht',norm_nonneg j,norm_nonneg y]

theorem peak_above {t : ℕ} (ht : 2 ≤ t) (y : Tangent) :
    chamber (peak t + embed (site 0 y)) unit ⊆ above := by
  intro x hx
  have hb := ((norm_le_pi_norm (x - (peak t + embed (site 0 y))) 0).trans
    (norm_le_radius _)).trans_lt hx
  change ‖x 0 - (peak t 0 + ((site 0 y 0):ℝ))‖ < 1 at hb
  rw [Real.norm_eq_abs,abs_lt,peak,Pi.single_eq_same,site_head,Int.cast_zero] at hb
  change 1/2 < x 0
  linarith only [hb.1,show (2:ℝ) ≤ t by exact_mod_cast ht]

theorem spot_square (t : ℕ) (y : Tangent) :
    radius (spot t 0 y)^2 ≥ (t:ℝ)^2 + ‖y‖^2 := by
  have hb := pow_le_pow_left₀ (norm_nonneg _) (lateral y) 2
  rw [Stress.Geometry.radius_sq] at hb
  rw [Stress.Geometry.radius_sq,spot,sub_dotProduct,dotProduct_sub,dotProduct_sub]
  have he : embed (site 0 y) 0 = 0 := by
    change ((site 0 y 0 : ℤ) : ℝ) = 0
    simp
  simp only [peak,single_dotProduct,dotProduct_single,Pi.single_eq_same,he,mul_zero,zero_mul]
  nlinarith only [hb,Nat.cast_nonneg (α := ℝ) t]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
