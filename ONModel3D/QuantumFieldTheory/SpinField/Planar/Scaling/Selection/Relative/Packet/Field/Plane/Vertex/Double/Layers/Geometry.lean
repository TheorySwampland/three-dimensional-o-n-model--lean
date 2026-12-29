module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Layers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Geometry
import Mathlib.Tactic.Linarith

/-! The half-step recentering leaves the integer normal height.
The two support regions keep quantitative normal margins under
inversion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (axis inversion)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Insertion.Radial (axisTime axisTime_zero)
open Plane.Projection (upper lower)

theorem centered_spot_height (t : ℕ) (y : Tangent) : (spot t 0 y+midshift) 0 = (t:ℝ) := by
  have h : embed (site 0 y) 0 = 0 := by
    change ((site 0 y 0:ℤ):ℝ) = 0
    simp
  rw [Pi.add_apply,midshift_axis,spot,Pi.sub_apply,peak,Pi.single_eq_same,h]
  ring

private theorem centered_spot_tail (t : ℕ) (y : Tangent) (i : Fin 2) :
    (spot t 0 y+midshift) i.succ = -(y i:ℝ) := by
  have h : embed (site 0 y) i.succ = (y i:ℝ) := by
    change ((site 0 y i.succ:ℤ):ℝ) = (y i:ℝ)
    simp
  rw [Pi.add_apply,spot,Pi.sub_apply,peak,midshift,h]
  simp

private theorem radius_sq_split (x : Point 2) :
    radius x^2 = x 0^2 + ∑ i : Fin 2, x i.succ^2 := by
  rw [Stress.Geometry.radius_sq,dotProduct,Fin.sum_univ_succ]
  simp only [pow_two]

theorem centered_spot_radius_sq (t : ℕ) (y : Tangent) :
    (t:ℝ)^2+‖y‖^2 ≤ radius (spot t 0 y+midshift)^2 := by
  rw [radius_sq_split,centered_spot_height]
  apply add_le_add_right
  simp only [centered_spot_tail,neg_sq]
  let S := ∑ i : Fin 2, (y i:ℝ)^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg y) hS).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).mpr fun i => ?_
  rw [Int.norm_eq_abs]
  apply (Real.le_sqrt (abs_nonneg _) hS).mpr
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun j : Fin 2 => (y j:ℝ)^2)
    (fun j _ => sq_nonneg (y j:ℝ)) (Finset.mem_univ i)

private theorem mirror_radius (x : Point 2) : radius (Collision.Mirror.point 0 x) = radius x := by
  unfold radius
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Collision.Mirror.point_apply]
  by_cases h : j = 0 <;> simp [h]

theorem mem_stripAbove {a R : ℝ} {x : Point 2} :
    x ∈ Collision.Mirror.point 0 '' stripBelow a R ↔ a ≤ x 0 ∧ radius x ≤ R := by
  constructor
  · rintro ⟨y,⟨hy,hR⟩,rfl⟩
    have he : Collision.Mirror.point 0 y 0 = -y 0 := by simp [Collision.Mirror.point_apply]
    exact ⟨by rw [he]; linarith only [hy],(mirror_radius y).trans_le hR⟩
  · rintro ⟨hx,hR⟩
    refine ⟨Collision.Mirror.point 0 x,⟨?_,(mirror_radius x).trans_le hR⟩,
      Collision.Mirror.point_involutive _ _⟩
    have he : Collision.Mirror.point 0 x 0 = -x 0 := by simp [Collision.Mirror.point_apply]
    change Collision.Mirror.point 0 x 0 ≤ -a
    rw [he]
    exact neg_le_neg hx

theorem inversion_stripBelow {a R : ℝ} (ha : 0 < a) :
    inversion '' stripBelow a R ⊆ stripBelow (a/R^2) a⁻¹ := by
  rintro _ ⟨x,⟨hx,hR⟩,rfl⟩
  have hn : x 0 ≤ 0 := by linarith only [hx,ha]
  have hI : (inversion x) 0 ≤ 0 := by
    rw [inversion_normal]
    exact div_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)
  have hm := inversion_margin ha (by rw [abs_of_nonpos hn]; linarith only [hx]) hR
  rw [abs_of_nonpos hI] at hm
  exact ⟨by linarith only [hm.1],hm.2⟩

theorem inversion_stripAbove {a R : ℝ} (ha : 0 < a) :
    inversion '' (Collision.Mirror.point 0 '' stripBelow a R) ⊆
      Collision.Mirror.point 0 '' stripBelow (a/R^2) a⁻¹ := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨hx,hR⟩ := mem_stripAbove.mp hx
  have hn : 0 ≤ x 0 := ha.le.trans hx
  have hI : 0 ≤ (inversion x) 0 := by
    rw [inversion_normal]
    exact div_nonneg hn (sq_nonneg _)
  have hm := inversion_margin ha (by rwa [abs_of_nonneg hn]) hR
  rw [abs_of_nonneg hI] at hm
  exact mem_stripAbove.mpr hm

theorem stripBelow_lower {a R : ℝ} (ha : 0 < a) : stripBelow a R ⊆ lower normal 0 := by
  rintro x ⟨hx,_⟩
  exact hx.trans_lt (neg_neg_of_pos ha)

theorem stripAbove_upper {a R : ℝ} (ha : 0 < a) :
    Collision.Mirror.point 0 '' stripBelow a R ⊆ upper normal 0 :=
  fun _ hx => ha.trans_le (mem_stripAbove.mp hx).1

theorem radius_remove_normal (x : Point 2) : radius (x-x 0 • axisTime) ≤ radius x := by
  have h₁ : 0 ≤ radius (x-x 0 • axisTime) := Real.sqrt_nonneg _
  have h₂ : 0 ≤ radius x := Real.sqrt_nonneg _
  apply (sq_le_sq₀ h₁ h₂).mp
  rw [radius_sq_split,radius_sq_split]
  have hz : (x-x 0 • axisTime) 0 = 0 := by
    simp only [Pi.sub_apply,Pi.smul_apply,axisTime_zero,smul_eq_mul,mul_one,sub_self]
  have htail (i : Fin 2) : (x-x 0 • axisTime) i.succ = x i.succ := by
    simp [axisTime,axis]
  simp only [hz,htail,zero_pow (by decide : 2 ≠ 0),zero_add]
  exact le_add_of_nonneg_left (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
