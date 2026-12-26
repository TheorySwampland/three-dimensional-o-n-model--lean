module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Axis
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Zero

/-! Reflection propagates a zero down a geometric sequence of radii.
Monotonicity and normalization at radius one rule out such a sequence.
Continuity away from zero holds on every tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter NonGaussian Scaling
open Scaling.Collision.Pole (tip tip_ne_zero tip_norm)
open Scaling.FirstZero.Return (Tail)
open Scaling.FirstZero.Orbit (zero_step reading_continuous_on)

variable {ν : History.State} {r : ℝ}

theorem profile_pos (A : Sample.Family ν) {U : Tail} (he : A.E ∈ U.val) (hr : 0 < r) :
    0 < profile A U r := by
  have hn : 0 ≤ profile A U r := ge_of_tendsto' (axial_limit A U hr) fun _ =>
    mul_nonneg (sq_nonneg _) (Threshold.axial_nonneg A.calibrate.free _)
  by_contra hp
  have hz (n : ℕ) : profile A U (r * (3/4 : ℝ)^n) = 0 := by
    induction n with
    | zero => rw [pow_zero, mul_one]; exact le_antisymm (le_of_not_gt hp) hn
    | succ n ih =>
      have hpos : 0 < r * (3/4 : ℝ)^n := by positivity
      refine zero_step (A.sample U) hpos ih ?_
      rw [pow_succ, ← mul_assoc]
      linarith only [hpos]
  obtain ⟨n,hlt⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hr) (by norm_num : (3/4 : ℝ) < 1)
  have hle := profile_anti A U (by positivity) ((lt_div_iff₀' hr).mp hlt).le
  rw [profile_one A he, hz] at hle
  exact one_pos.not_ge hle

theorem profile_continuous (A : Sample.Family ν) (U : Tail) (hr : 0 < r) :
    ContinuousAt (profile A U) r := by
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  have hx := smul_ne_zero hr.ne' tip_ne_zero
  obtain ⟨δ,hδ,hb⟩ := reading_continuous_on (A.sample U).toSeparatedBound 1 hx.symm hε
  refine ⟨δ,hδ,fun {t} ht => hb (A.sample U) (v := t • tip) ?_⟩
  rwa [dist_eq_norm, ← sub_smul, norm_smul, tip_norm, mul_one, ← dist_eq_norm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
