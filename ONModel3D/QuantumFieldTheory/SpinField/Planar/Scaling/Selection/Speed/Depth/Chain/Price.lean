module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Multiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The enlarged reference radius cancels between the two axial ratios. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian.Threshold (axial axial_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match
open Selection.Observation.Estimate

variable {ν : State} {α C z : ℝ} {l m u : ℕ}

theorem price_square (g : Growth ν α C) (hl : 1 ≤ l) (hu : 1 ≤ u) (hb : 100*u ≤ width m)
    (hz : |Stair.multiplier ν m l z| ≤ 2) :
    z^2 * Single.price ν α (reference l) (reference l * u) ^ 2 ≤
      Stair.allowance C 2 * C^4 * saving α (width m) u := by
  let b := width m
  let r := reference l
  have hr : l ≤ r := by unfold r reference width; omega
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (hl.trans hr)
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hu' : 0 < (u:ℝ) := Nat.cast_pos.mpr hu
  have hg : Single.gain α r (r*u) = ((u:ℝ)^α)⁻¹ := by
    rw [Single.gain,Nat.cast_mul,show (r:ℝ)/(r*u:ℝ) = (u:ℝ)⁻¹ by field_simp,
      Real.inv_rpow hu'.le]
  have h₁ := Recovery.Layer.Match.axial_ratio g hl hr
  have h₂ := Recovery.Layer.Match.axial_ratio g (Nat.mul_pos (hl.trans hr) hu) (radius_le hl hb)
  have ht : (axial ν l / axial ν (b*l)) * (axial ν (r*u) / axial ν r) ≤
      C^4 * ((b:ℝ)/u)^2 := by
    have hp := axial_pos g.free
    calc
      _ = (axial ν l / axial ν r) * (axial ν (r*u) / axial ν (b*l)) := by ring
      _ ≤ _ := (mul_le_mul h₁ h₂ (div_pos (hp _) (hp _)).le
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by
          change C^2 * ((r:ℝ)/l)^2 * (C^2 * (((b*l:ℕ):ℝ)/((r*u:ℕ):ℝ))^2) = _
          rw [Nat.cast_mul,Nat.cast_mul]
          field_simp)
  refine (mul_le_mul_of_nonneg_right (Stair.multiplier_bound g hl hz)
    (sq_nonneg _)).trans ?_
  change Stair.allowance C 2 * (axial ν l / axial ν (b*l)) *
    Single.price ν α r (r*u)^2 ≤ Stair.allowance C 2 * C^4 * saving α b u
  rw [Single.price,mul_pow,div_pow,leg_sq g.free,leg_sq g.free,hg]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (sq_nonneg (((u:ℝ)^α)⁻¹)))
    (Stair.allowance_nonneg C 2)).trans_eq ?_)
  · ring
  unfold saving
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
