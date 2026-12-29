module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Use the magnetic multiplier to pay both charges at the distance
between a pair. After cancellation only the inverse-square kernel
on the coarse lattice remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian.Threshold (axial axial_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match
open Selection.Observation.Estimate

def rate (C : ℝ) := Stair.allowance C 2 * C^2 * 200^2

theorem rate_nonneg (C : ℝ) : 0 ≤ rate C :=
  mul_nonneg (mul_nonneg (Stair.allowance_nonneg C 2) (sq_nonneg _)) (sq_nonneg _)

variable {ν : State} {α C z : ℝ} {l m n u : ℕ}

private theorem scaled_leg (g : Growth ν α C) (hl : 1 ≤ l)
    (hz : |Stair.multiplier ν m l z| ≤ 2)
    (hu : 1 ≤ u) (hm : u ≤ width m) (hn : n+1 ≤ 200*u) :
    z^2 * (leg ν (u*l) / leg ν l)^2 ≤
      rate C * (width m:ℝ)^2 * (((n:ℝ)+1)^2)⁻¹ := by
  have hp := axial_pos g.free
  have hb : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hu' : 0 < (u:ℝ) := Nat.cast_pos.mpr hu
  have ht : ((width m*l:ℕ):ℝ)/((u*l:ℕ):ℝ) ≤ 200 * (width m:ℝ) / (n+1:ℝ) := by
    have hn' : (n:ℝ)+1 ≤ 200*(u:ℝ) := by exact_mod_cast hn
    rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ hl'.ne',
      div_le_div_iff₀ hu' (by positivity)]
    exact (mul_le_mul_of_nonneg_left hn' hb.le).trans_eq (by ring)
  have ha := Recovery.Layer.Match.axial_ratio g (Nat.mul_pos hu hl) (Nat.mul_le_mul_right l hm)
  rw [div_pow,leg_sq g.free,leg_sq g.free]
  refine (mul_le_mul_of_nonneg_right (Stair.multiplier_bound g hl hz)
    (div_pos (hp _) (hp _)).le).trans ?_
  have hp₀ := hp l
  rw [mul_assoc,show axial ν l / axial ν (width m*l) * (axial ν (u*l) / axial ν l) =
    axial ν (u*l) / axial ν (width m*l) by field_simp]
  refine (mul_le_mul_of_nonneg_left (ha.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) (sq_nonneg _)))
    (Stair.allowance_nonneg C 2)).trans_eq ?_
  rw [div_pow,div_eq_mul_inv,rate]
  ring

theorem near_price (g : Growth ν α C) (hl : 1 ≤ l)
    (hz : |Stair.multiplier ν m l z| ≤ 2) (hn : n < 199) :
    z^2 ≤ rate C * (width m:ℝ)^2 * (((n:ℝ)+1)^2)⁻¹ := by
  simpa only [one_mul,div_self (leg_pos g.free l).ne',one_pow,mul_one] using
    scaled_leg g hl hz (u := 1) (n := n) le_rfl (width_pos m) (by omega)

theorem far_price (g : Growth ν α C) (hl : 1 ≤ l)
    (hz : |Stair.multiplier ν m l z| ≤ 2) (hn : 199 ≤ n) (hnb : n < width m) :
    z^2 * (leg ν (wallRadius l n) / leg ν l)^2 ≤
      rate C * (width m:ℝ)^2 * (((n:ℝ)+1)^2)⁻¹ :=
  scaled_leg g hl hz (u := (n+1)/100) (by omega) (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
