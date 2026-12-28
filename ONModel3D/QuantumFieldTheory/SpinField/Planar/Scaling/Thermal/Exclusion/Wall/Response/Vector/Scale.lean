module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Scale.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell
import Mathlib.Tactic.FieldSimp

/-! At a radius where the outer shell carries half the mass,
the two endpoint comparison gives a strict gain over quadratic
growth. Otherwise the box sum grows by at most a factor of two
upon doubling the radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Scale

open Critical NonGaussian StatisticalMechanics.PhaseDiagram
open Length (X positive)
open Critical.Drop (Regular)
open scoped Topology

variable {β δ C K : ℝ} {r R t : ℕ}

private theorem small (hb : β ∈ Set.Ioc 0 betaChi)
    (hr : 1 ≤ r) (hR : r ≤ R) (hd : δ ≤ 1) (hne : (R:ℝ) ≤ K*r) :
    X β R ≤ slidingConstant*K^2 * ((R:ℝ)/r)^(2-δ) * X β r := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R:ℝ) := hr'.trans_le (Nat.cast_le.mpr hR)
  have hx := positive hb r
  have hk := slidingConstant_pos
  have hs := free_regular hb
  have hu := sliding_of_reflection hs.reflection hs.symmetric hs.nonneg hr hR
  have ht : ((R:ℝ)/r)^2 ≤ K^2 :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hr').mpr hne) 2
  have hp := Real.one_le_rpow ((one_le_div hr').mpr (Nat.cast_le.mpr hR))
    (by linarith only [hd] : (0:ℝ) ≤ 2-δ)
  calc
    _ ≤ slidingConstant * (X β r / (r:ℝ)^2) * (R:ℝ)^2 :=
      (div_le_iff₀ (by positivity)).mp hu
    _ = slidingConstant * ((R:ℝ)/r)^2 * X β r := by rw [div_pow]; ring
    _ ≤ slidingConstant * K^2 * X β r := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hp) hx.le

private theorem shell (hb : β ∈ Set.Ioc 0 betaChi)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (htR : t ≤ R) (hR : R ≤ 3*t)
    (hd : δ ≤ 1) (hC : 0 < C)
    (ha : Critical.Drop.axial (XY.freeState β) t ≤
      C * ((r:ℝ)/t)^(1+δ) * (X β r / (r:ℝ)^3))
    (hm : X β t ≤ X β R / 2) :
    X β R ≤ (54*27*C) * ((R:ℝ)/r)^(2-δ) * X β r := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hR' : 0 < (R:ℝ) := ht'.trans_le (Nat.cast_le.mpr htR)
  have hx := positive hb r
  have hu := (Record.Axis.regular_shell (free_regular hb) (ht.trans htR) htR hm).trans ha
  change 1 / 54 * (X β R / (R:ℝ)^3) ≤ _ at hu
  have hpow : ((r:ℝ)/t)^(1+δ) * ((t:ℝ)/r)^3 = ((t:ℝ)/r)^(2-δ) := by
    rw [show (r:ℝ)/t = ((t:ℝ)/r)⁻¹ from (inv_div _ _).symm,
      Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity),
      ← Real.rpow_ofNat,← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hu
  calc
    _ ≤ 54 * (C * ((r:ℝ)/t)^(1+δ) * (X β r / (r:ℝ)^3)) * (R:ℝ)^3 := by
      linarith only [hu]
    _ ≤ 54 * (C * ((r:ℝ)/t)^(1+δ) * (X β r / (r:ℝ)^3)) * (3*(t:ℝ))^3 := by
      gcongr
      exact_mod_cast hR
    _ = (54*27*C) * ((t:ℝ)/r)^(2-δ) * X β r := by rw [← hpow,div_pow]; ring
    _ ≤ _ := by
      have he : 0 ≤ 2-δ := by linarith only [hd]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
          (Nat.cast_le.mpr htR) hr'.le) he) (by positivity)) hx.le

private theorem double (hr : 1 ≤ r) (ht : 2*t ≤ R) (hd : δ ≤ 1) :
    2 * ((t:ℝ)/r)^(2-δ) ≤ ((R:ℝ)/r)^(2-δ) := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have he : 1 ≤ 2-δ := by linarith only [hd]
  refine (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le one_le_two he)
    (by positivity)).trans ?_
  rw [← Real.mul_rpow (by positivity) (by positivity),← mul_div_assoc]
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast ht) hr'.le) (zero_le_one.trans he)

/-- The constants work at all temperatures through the threshold
and at all positive radii, without a restriction by the mass. -/
theorem strict (ht : Current.BoundedTwist) :
    ∃ δ A : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < A ∧
      ∀ β ∈ Set.Ioc 0 betaChi, ∀ r R : ℕ, 1 ≤ r → r ≤ R →
        X β R ≤ A * ((R:ℝ)/r)^(2-δ) * X β r := by
  obtain ⟨δ,C,K,hδ,hd,hC,hK,ha⟩ := axial ht
  let A := max (slidingConstant*(3*K)^2) (54*27*C)
  have hA : 0 < A := lt_max_of_lt_right (by positivity)
  refine ⟨δ,A,hδ,hd,hA,fun β hb r R hr hR => ?_⟩
  have hx := positive hb r
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hk : (r:ℝ) ≤ K*r := le_mul_of_one_le_left hr'.le hK
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    let t := R/2
    have ht₁ : 2*t ≤ R := by unfold t; omega
    have ht₂ : R ≤ 2*t+1 := by unfold t; omega
    rcases le_or_gt (K*r) (t:ℝ) with h | h
    · have hrt : r ≤ t := Nat.cast_le.mp (hk.trans h)
      have htR : t < R := by omega
      rcases le_or_gt (X β t) (X β R/2) with hm | hm
      · refine (shell hb hr (hr.trans hrt) htR.le (by omega) hd hC (ha β hb r t hr h)
          hm).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
          (by positivity)) hx.le
      have hu := ih t htR hrt
      have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (double hr ht₁ hd) hA.le) hx.le
      linarith only [hm,hu,hw]
    have ht₃ : (R:ℝ) ≤ 2*(t:ℝ) + 1 := by exact_mod_cast ht₂
    have he : (R:ℝ) ≤ (3*K)*r := by
      linarith only [ht₃,h,hk,show (1:ℝ) ≤ r from Nat.one_le_cast.mpr hr]
    exact (small hb hr hR hd he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) hx.le)

/-- The magnetic factor in a row decays strictly faster than
the inverse square root, with one constant for the entire band. -/
theorem level_decay (ht : Current.BoundedTwist) :
    ∃ σ C : ℝ, 1/2 < σ ∧ 0 < C ∧ ∀ β ∈ Set.Ioc 0 betaChi, ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      Length.Weak.level β R ≤ C * ((r:ℝ)/R)^σ * Length.Weak.level β r := by
  obtain ⟨δ,A,hδ,_,hA,h⟩ := strict ht
  refine ⟨(1+δ)/2,Real.sqrt A,by linarith only [hδ],by positivity,?_⟩
  intro β hb r R hr hR
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hq : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hR)
  have hx := Length.Weak.level_pos hb hr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hA.le,Length.Weak.level_sq hb,Length.Weak.level_sq hb,
    ← Real.rpow_mul_natCast (by positivity),Nat.cast_two,div_mul_cancel₀ _ (by norm_num)]
  have hpow : ((r:ℝ)/R)^(1+δ) = ((R:ℝ)/r)^(2-δ) / ((R:ℝ)/r)^3 := by
    rw [show (r:ℝ)/R = ((R:ℝ)/r)⁻¹ from (inv_div _ _).symm, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity),← Real.rpow_ofNat,← Real.rpow_sub (by positivity)]
    congr 1
    ring
  refine (div_le_div_of_nonneg_right (h β hb r R hr hR) (by positivity)).trans_eq ?_
  rw [hpow,div_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Scale

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open NonGaussian.Budget
open NonGaussian (betaChi)

theorem uniform_upper_of_twist (ht : Current.BoundedTwist) :
    ∃ δ B : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ D : ℝ, Upper D (2-δ) B := by
  obtain ⟨δ,A,hδ,hd,hA,h⟩ := Exclusion.Wall.Response.Vector.Scale.strict ht
  refine ⟨δ,Real.logb 2 A,hδ,hd,fun _ β hb i j hij _ => ?_⟩
  have hβ := in_band hb
  have hu := h β hβ (2^i) (2^j) (one_le_pow₀ one_le_two) (Nat.pow_le_pow_right (by decide) hij)
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two] at hu
  have hl := Real.logb_le_logb_of_le one_lt_two (positive hβ _) hu
  rw [Real.logb_mul (by positivity) (positive hβ _).ne',Real.logb_mul hA.ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_div (by positivity)
      (by positivity), logb_two_pow, logb_two_pow] at hl
  unfold dyadicLog
  linarith only [hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
