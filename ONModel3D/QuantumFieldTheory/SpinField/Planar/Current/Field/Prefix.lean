module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Dose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative
import Mathlib.Tactic.FieldSimp

/-! Testing a strictly smaller absorption box at the same physical
field. No inversion of the magnetization curve and no regularity input
at the smaller radius are needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open MeasureTheory NonGaussian Threshold
open Critical (slidingConstant slidingConstant_pos)
open Scaling.Record.Axis (density_upper quadratic)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s t : ℕ} {A B ε : ℝ}

/-- The three dimensionless quantities in the first-entry estimate,
with the loss in the scale ratio made explicit. -/
theorem prefix_bounds (hν : IsFreeBoundaryState betaChi ν) (hA : 0 ≤ A) (hB : 0 < B)
    (ht : 1 ≤ t) (hts : t ≤ s)
    (hm : magnet (dose ν s) ≤ B * Real.sqrt (boxDensity ν s)) :
    A * magnet (dose ν s) ^ 2 / boxDensity ν t ≤
      A * B ^ 2 * slidingConstant * ((t : ℝ) / s) ∧
    (t : ℝ) ^ 3 * dose ν s * magnet (dose ν s) ≤ B * ((t : ℝ) / s) ^ 3 ∧
    A * magnet (dose ν s) / (dose ν s * boxSum ν t) ≤
      A * B * slidingConstant * ((s : ℝ) / t) ^ 2 := by
  have hs := ht.trans hts
  have hh := dose_pos hν hs
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hu := boxDensity_pos hν hs
  refine ⟨?_,?_,?_⟩
  · have hsq := pow_le_pow_left₀ (magnet_pos hh).le hm 2
    rw [mul_pow, Real.sq_sqrt hu.le] at hsq
    rw [div_le_iff₀ (boxDensity_pos hν ht)]
    calc
      _ ≤ A * (B^2 * (slidingConstant * ((t : ℝ)/s) * boxDensity ν t)) :=
        mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left
          (density_upper hν ht hts) (sq_nonneg _))) hA
      _ = _ := by ring
  · refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (t : ℝ)^3 * dose ν s)).trans_eq ?_
    rw [dose]
    field_simp
  · rw [div_le_iff₀ (mul_pos hh (boxSum_pos hν t))]
    have h := (dose_test_iff hν hs).mp hm
    have hq := (div_le_iff₀ (boxSum_pos hν t)).mp (quadratic hν ht hts)
    rw [ward hh]
    calc
      _ ≤ A * (dose ν s * (B * (slidingConstant * ((s : ℝ)/t)^2 * boxSum ν t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.trans
          (mul_le_mul_of_nonneg_left hq hB.le)) hh.le) hA
      _ = _ := by ring

/-- A single integer shrink factor works for every tested radius. The
last bound is uniform in the smaller radius and the field. -/
theorem shrink (hν : IsFreeBoundaryState betaChi ν) (hA : 0 ≤ A) (hB : 0 < B)
    (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ D : ℝ, 0 < D ∧ ∀ s : ℕ, k ≤ s →
      magnet (dose ν s) ≤ B * Real.sqrt (boxDensity ν s) →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ s ∧ s ≤ 2 * k * t ∧
        A * magnet (dose ν s) ^ 2 / boxDensity ν t ≤ ε ∧
        (t : ℝ) ^ 3 * dose ν s * magnet (dose ν s) ≤ 1 ∧
        A * magnet (dose ν s) / (dose ν s * boxSum ν t) ≤ D := by
  let C := A * B ^ 2 * slidingConstant
  obtain ⟨k,hk⟩ := exists_nat_gt (max (1 : ℝ) (max B (C/ε)))
  have hk' := (le_max_left ..).trans hk.le
  have hk₁ := Nat.one_le_cast.mp hk'
  have hk₀ := zero_lt_one.trans_le hk'
  have hD := slidingConstant_pos
  refine ⟨k,hk₁,1 + A * B * slidingConstant * (2 * (k : ℝ)) ^ 2,
    by positivity,fun s hs hm => ?_⟩
  let t := s / k
  have ht : 1 ≤ t := Nat.div_pos hs hk₁
  have hts : t ≤ s := Nat.div_le_self ..
  have hkt : k * t ≤ s := Nat.mul_div_le s k
  have hst : s ≤ 2 * k * t := by
    have h := Nat.lt_mul_div_succ s hk₁
    have h' : k * (t + 1) ≤ k * (t+t) := Nat.mul_le_mul_left k (Nat.add_le_add_left ht t)
    exact h.le.trans (h'.trans_eq (by ring))
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr (hk₁.trans hs)
  have hsmall : (t : ℝ) / s ≤ 1 / k := by
    rw [div_le_div_iff₀ hs' hk₀, one_mul, mul_comm]
    exact_mod_cast hkt
  have hlarge : (s : ℝ) / t ≤ 2 * k := by
    rw [div_le_iff₀ ht']
    exact_mod_cast hst
  obtain ⟨h₁,h₂,h₃⟩ := prefix_bounds hν hA hB ht hts hm
  refine ⟨t,ht,hts,hst,h₁.trans ?_,h₂.trans ?_,h₃.trans ?_⟩
  · refine (mul_le_mul_of_nonneg_left hsmall (show 0 ≤ C by unfold C; positivity)).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hk₀, mul_comm]
    exact (div_le_iff₀ hε).mp ((le_max_right ..).trans ((le_max_right ..).trans hk.le))
  · have hq := pow_le_of_le_one (show 0 ≤ (t : ℝ)/s by positivity)
      ((div_le_one hs').mpr (Nat.cast_le.mpr hts)) (by decide : (3:ℕ) ≠ 0)
    refine (mul_le_mul_of_nonneg_left (hq.trans hsmall) hB.le).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_one hk₀]
    exact (le_max_left ..).trans ((le_max_right ..).trans hk.le)
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlarge 2)
      (by positivity : 0 ≤ A * B * slidingConstant)).trans (le_add_of_nonneg_left zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
