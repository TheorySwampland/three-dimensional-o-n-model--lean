module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Gram
import Mathlib.Tactic.Linarith

/-! An affine relation on rays implies the exact density identity.
The inverse direction also constructs the recentered exterior
test whenever the translated support remains in positive time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
open QFTInfra.Foundation (radius)
open Cayley (Far)
variable {l : Spacing}

def Local (Δ : ℝ) (u : Point 2) (a : ℝ) (f g : Test Q c) : Prop :=
  ∀ x, g.f x = a^(3-Δ) * f.f (a • x+u)

theorem localize_cancel (ha : 0 < a) (i : Fin 3) (t : ℝ) (z : Coord) :
    localize i t a (place i t a z) = z := by
  simp only [place,localize,Function.comp_apply]
  rw [show move i (-t) (move i t (scale a⁻¹ z)) = scale a⁻¹ z from by
    simpa only [neg_neg] using move_cancel i (-t) (scale a⁻¹ z),scale_cancel ha]

theorem localized (ha : 0 < a) (h : Local Δ (t • axis i) a f g) :
    Maps Δ f g (localize i t a) := by
  refine maps_of_inverse ?_ (B := place i t a) ?_ (localize_cancel ha i t)
  · refine changes fun x _ => ⟨_,a,ha,localize_at ha i t x,?_⟩
    rw [h,smul_inv_smul₀ ha.ne',sub_add_cancel]
  refine changes fun x _ => ⟨_,a⁻¹,inv_pos.mpr ha,place_at ha i t x,?_⟩
  rw [h,inv_rpow ha.le,inv_mul_cancel_left₀ (rpow_pos_of_pos ha _).ne']

theorem at_center (ha : 0 < a) (h : Maps Δ f g (localize i t a)) :
    Local Δ (t • axis i) a f g := by
  intro x
  by_cases hu : f.f (a • x+t • axis i) = 0
  · rw [hu,mul_zero]
    by_contra hg
    obtain ⟨y,hy,he⟩ := h.onto _ _ ((ray_iff (Δ := Δ) one_pos).mpr ⟨hg,rfl⟩)
    have hh := congrArg (place i t a) he
    rw [place_cancel ha,place_at ha] at hh
    rw [hh] at hy
    exact ((ray_iff (mul_pos one_pos (inv_pos.mpr ha))).mp hy).1 hu
  have he := h.forward _ _ ((ray_iff (Δ := Δ) one_pos).mpr ⟨hu,rfl⟩)
  rw [localize_at ha,one_mul,add_sub_cancel_right,inv_smul_smul₀ ha.ne',ray_iff ha,
    one_rpow,one_mul] at he
  rw [← he.2,← neg_sub Δ 3,rpow_neg ha.le,inv_mul_cancel_left₀ (rpow_pos_of_pos ha _).ne']

theorem center_far (d : Scalar.Law Q c Δ) (hf : Far f)
    (hs : Safe f u) (ha : 0 < a) (hu : a + radius u ≤ 1) :
    Far (center d hs ha) := by
  intro x hx
  have hm : a • x + u ∈ tsupport ⇑f.f :=
    shifted_support (Cayley.resize_support d ha hx)
  have hb : 1 < radius (a • x + u - 0) := Channel.remote false hf hm
  rw [sub_zero] at hb
  have ht := Stress.Insertion.Wick.radius_comp (a • x + u) u
  rw [add_sub_cancel_right,Stress.Geometry.radius_smul ha.le] at ht
  have hp : 1 < radius x := by
    by_contra! hn
    linarith only [hb,ht,hu,mul_le_of_le_one_right ha.le hn]
  exact one_lt_pow₀ hp (by decide : (2:ℕ) ≠ 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
