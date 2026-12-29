module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Normal.Spread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed total heat gap controls all the differences in an axial
Newton interpolant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Axial

open MeasureTheory
open Recovery.Plane
open Light.Plane (forward forward_norm)
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}

private theorem split_length {k l : ℕ} (hl : 0 < l) (hk : 16 * l ≤ k) :
    ∃ L : ℕ, 0 < L ∧ (2 * (8 * L)) * l ≤ k ∧
      8192 / ((L : ℝ) + 1) ≤ (131072 / (k : ℝ)) * (l : ℝ) := by
  let L := k / (16 * l)
  have hden : 0 < 16 * l := Nat.mul_pos (by decide) hl
  have hkpos : 0 < k := hden.trans_le hk
  have hL : 0 < L := Nat.div_pos hk hden
  have hcost : (2 * (8 * L)) * l ≤ k := by
    calc
      _ = L * (16 * l) := by ring
      _ ≤ k := Nat.div_mul_le_self k (16 * l)
  have hnext : k < (L + 1) * (16 * l) :=
    (Nat.div_lt_iff_lt_mul hden).mp (Nat.lt_succ_self L)
  have hnextR : (k : ℝ) < ((L : ℝ) + 1) * (16 * (l : ℝ)) := by exact_mod_cast hnext
  refine ⟨L, hL, hcost, ?_⟩
  calc
    _ ≤ (131072 * (l : ℝ)) / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hkpos)]
      nlinarith only [hnextR]
    _ = _ := by ring

private theorem difference_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V A : E →L[ℂ] E) (l k : ℕ) :
    ‖(V - 1) ^ l * A ^ k‖ = ‖(1 - V) ^ l * A ^ k‖ := by
  rw [show V - 1 = (-1 : ℂ) • (1 - V) by rw [neg_one_smul, neg_sub], smul_pow,
    smul_mul_assoc, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

theorem power_bound (hν : IsFreeBoundaryState betaChi ν) {m k : ℕ} (hk : 16 * m ≤ k)
    (l : ℕ) (hl : 0 < l) (hm : l ≤ m) :
    ‖(Cone.U hν 0 ^ 2 - 1) ^ l * (forward hν) ^ k‖ ≤ ((131072 / (k : ℝ)) * (l : ℝ)) ^ l := by
  obtain ⟨L, hL, hcost, hcoef⟩ := split_length hl ((Nat.mul_le_mul_left 16 hm).trans hk)
  have hs := Cone.spread_power (Cone.U_sq_norm hν 0) (forward_norm hν)
    ((Cone.forward_commute hν 0).symm.pow_left 2) 1 (2 * (8 * L)) l k hcost
  simp only [pow_one, Nat.cast_one, one_mul] at hs
  rw [difference_norm]
  exact hs.trans (pow_le_pow_left₀ (norm_nonneg _)
    ((Cone.bound hν 0 L hL).trans hcoef) l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Axial
end
