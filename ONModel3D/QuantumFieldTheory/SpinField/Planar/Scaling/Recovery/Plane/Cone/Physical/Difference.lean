module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split the heat time into equal gaps to bound higher spatial
differences on the physical Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (Hilbert nested_le time)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "hV" => nested_le U hW
local notation "H" => Hilbert hν hV ht
local notation "τ" => time hν hV ht
local notation "L" => shift hν hW ht

theorem power_shift (y : ℂ) (m : ℕ) : L y ^ m = L (m • y) := by
  induction m with
  | zero => rw [pow_zero,zero_nsmul,shift_zero]
  | succ m ih => rw [pow_succ,ih,succ_nsmul,shift_add]

private theorem heat_pow {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    (τ ((u:ℂ)*Complex.I))^m = τ ((((m:ℝ)*u:ℝ):ℂ)*Complex.I) := by
  induction m with
  | zero => simp [Light.Plane.time_zero]
  | succ m ih =>
    have h₁ : 0 ≤ (((((m:ℝ)*u:ℝ):ℂ)*Complex.I).im) := by
      simpa using mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ)) hu
    have h₂ : 0 ≤ (((u:ℂ)*Complex.I).im) := by simpa using hu
    have he : (m:ℝ)*u+u = ((m+1:ℕ):ℝ)*u := by
      push_cast
      ring
    rw [pow_succ,ih,← Light.Plane.time_add hν hV ht h₁ h₂,
      ← add_mul,← Complex.ofReal_add,he]

/-- Splitting the heat interval into (m) gaps gives geometric decay
of the (m)-th spatial difference. -/
theorem heat_difference (y : ℂ) {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 0 < m)
    (hy : 8388608*(m:ℝ)*‖y‖ ≤ s) :
    ‖(1-L y)^m * τ ((s:ℂ)*Complex.I)‖ ≤ (1/8:ℝ)^m := by
  let u := s/(m:ℝ)
  let S := τ ((u:ℂ)*Complex.I)
  let R := 1-L y
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hu : 0 < u := div_pos hs hm'
  have hpow : S^m = τ ((s:ℂ)*Complex.I) := by
    change (τ ((u:ℂ)*Complex.I))^m = _
    have he : (m:ℝ)*u = s := by
      dsimp only [u]
      field_simp [hm'.ne']
    rw [heat_pow hν hW ht hu.le,he]
  have hcomm : Commute R S := (Commute.one_left _).sub_left
    (shift_time hν hW ht y (z := (u:ℂ)*Complex.I) (by simpa using hu.le))
  have hcoef : 1048576*‖y‖/u ≤ 1/8 := by
    apply (div_le_iff₀ hu).mpr
    dsimp only [u]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hm').mpr
    nlinarith only [hy]
  have hnorm : ‖R*S‖ ≤ 1/8 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simpa only [R,S,mul_apply_eq_comp,sub_apply,one_apply_eq_self] using
      (shift_estimate hν hW ht y hu x).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg x))
  change ‖R^m * τ ((s:ℂ)*Complex.I)‖ ≤ _
  rw [← hpow,← hcomm.mul_pow]
  exact (norm_pow_le' (R*S) hm).trans (pow_le_pow_left₀ (norm_nonneg (R*S)) hnorm m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
