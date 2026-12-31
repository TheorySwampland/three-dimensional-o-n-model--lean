module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In the unturned frame, opposite dilations of an exterior test
and its inversion are separated by a distance of order s⁻¹. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm

open Critical Critical.Interaction Real Set
open Stress.Geometry (radius_smul)
open Cap.Scalar (Test)
open Cap.Cayley (Far height radial radial_value resize_value)
open QFTInfra.Foundation (Point)

variable {Q : FieldLaw 2} {c Δ s : ℝ} {a : Test Q c} (d : Scalar.Law Q c Δ)
    {x y : Point 2}

theorem triangle (x y : Point 2) : radius y - radius x ≤ radius (x-y) := by
  rw [Collision.radius_eq_length,Collision.radius_eq_length,Collision.radius_eq_length]
  have h := norm_sub_norm_le (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  rw [norm_sub_rev] at h
  exact h

theorem outside (h : Far a) (hx : a.f x ≠ 0) : 1 < radius x := by
  by_contra! he
  exact (h _ (subset_closure hx)).not_ge
    (by simpa only [one_pow,Cayley.height] using pow_le_pow_left₀ (show 0 ≤ radius x from sqrt_nonneg _) he 2)

theorem inside (h : Far a) (hx : (radial d a).f x ≠ 0) : radius x < 1 := by
  have hz : a.f (Disk.turn 0 1 x) ≠ 0 := fun he =>
    hx (by rw [radial_value,he,mul_zero])
  have hy := outside h hz
  have ht := Disk.turn_radius 0 one_pos ((radial d a).upper x (subset_closure hx))
  rw [Cayley.origin,sub_zero,sub_zero,one_pow,one_div] at ht
  rw [ht] at hy
  exact lt_of_not_ge fun he => hy.not_ge (inv_le_one_of_one_le₀ he)

theorem separated (h : Far a) (hs : s ∈ Ioc (0:ℝ) (1/2))
    (hx : ((radial d a).resize d.scales (inv_pos.mpr hs.1)).f x ≠ 0)
    (hy : (a.resize d.scales hs.1).f y ≠ 0) :
    (1/2:ℝ)/s ≤ radius (x-y) := by
  have he := inside d h (x := s⁻¹ • x) fun hz => hx (by rw [resize_value d,hz,mul_zero])
  have hf := outside h (x := s • y) fun hz => hy (by rw [resize_value d,hz,mul_zero])
  have ha : radius x < s := by
    have hp : radius (s⁻¹ • x) = s⁻¹*radius x := radius_smul (inv_nonneg.mpr hs.1.le) _
    rw [hp,inv_mul_lt_iff₀ hs.1,mul_one] at he
    exact he
  have hp : radius (s • y) = s*radius y := radius_smul hs.1.le _
  rw [hp] at hf
  apply le_trans _ (triangle x y)
  rw [div_le_iff₀' hs.1]
  linarith only [hf,mul_lt_mul_of_pos_left ha hs.1,
    pow_le_pow_left₀ hs.1.le hs.2 2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm
