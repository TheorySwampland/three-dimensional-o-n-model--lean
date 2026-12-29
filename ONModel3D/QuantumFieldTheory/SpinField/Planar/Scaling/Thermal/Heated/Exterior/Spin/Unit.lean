module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Probe
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! The conversion between the probe and the natural one-leg scale
is bounded on every shell of fixed positive physical radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root.Pulse.Far
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {a : ℝ}
    {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}

open NonGaussian.Threshold (boxDensity boxSum_pos boxSum_mono boxSum_scale)

private theorem density_le (hν : IsFreeBoundaryState betaChi ν)
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    boxDensity ν r ≤ max 1 Critical.slidingConstant * max 1 (((n:ℝ)/r)^3) * boxDensity ν n := by
  have hu : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hv : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hs := boxSum_pos hν n
  have hc := le_max_left (1:ℝ) Critical.slidingConstant
  have ht := le_max_left (1:ℝ) (((n:ℝ)/r)^3)
  have hnn : 0 ≤ boxDensity ν n := by unfold boxDensity; positivity
  rcases le_total r n with h | h
  · calc
      _ ≤ ((n:ℝ)/r)^3 * boxDensity ν n := by
        rw [boxDensity, boxDensity, div_pow, div_mul_div_cancel₀' (pow_ne_zero 3 hu.ne')]
        exact div_le_div_of_nonneg_right (boxSum_mono hν h) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_mul_of_one_le_left (zero_le_one.trans ht) hc)) hnn
  have hs' := boxSum_scale hν hn h
  have hg : 0 ≤ Critical.slidingConstant * (boxSum ν n / (n:ℝ)^2) :=
    (div_nonneg (boxSum_pos hν r).le (sq_nonneg _)).trans hs'
  calc
    _ = boxSum ν r / (r:ℝ)^2 / r := by rw [boxDensity,div_div,pow_succ]
    _ ≤ Critical.slidingConstant * (boxSum ν n / (n:ℝ)^2) / n :=
      div_le_div₀ hg hs' hu (Nat.cast_le.mpr h)
    _ = Critical.slidingConstant * boxDensity ν n := by
      rw [boxDensity,pow_succ (n:ℝ) 2,← div_div, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
      (le_mul_of_one_le_right (zero_le_one.trans hc) ht)) hnn

private theorem probe_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) :
    ∃ K > (0:ℝ), ∀ᶠ n in atTop, ∀ hn : 0 < n,
      (probeUnit ν S p (reciprocal n hn)).val ^ 2 * boxDensity ν n ≤ K := by
  obtain ⟨L,_,hL,_,h⟩ := Dose.mass_comparable hν hS hp
  refine ⟨L⁻¹,inv_pos.mpr hL,?_⟩
  have hδ : Vanishing (fun i : ℕ => Dose.mesh i) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    simp only [Function.comp_apply, Dose.mesh, reciprocal, max_eq_left hi]
  filter_upwards [h, (Ratio.tendsto_atBot_of_vanishing hδ).eventually
    (probe_pos hν hS hp)] with n hn hpos hnp
  have hm := hn.1
  rw [Dose.probeMass] at hm
  change 0 < probeNorm ν S p (Dose.mesh n) at hpos
  rw [← show Dose.mesh n = reciprocal n hnp from
    Subtype.ext (by simp only [Dose.mesh, reciprocal, max_eq_left (show 1 ≤ n from hnp)])]
  simp only [probeUnit, dite_eq_left hpos, boxDensity, inv_pow]
  rw [inv_mul_le_iff₀ (by positivity), div_le_iff₀ (by positivity), mul_right_comm, ← div_eq_mul_inv,
    le_div_iff₀ hL, mul_comm (boxSum ν n)]
  exact hm

/-- A common bound at any fixed positive reporting radius. -/
theorem shell_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : 0 < a) :
    ∃ D > (0:ℝ), ∀ᶠ n in atTop, ∀ hn : 0 < n,
      (probeUnit ν S p (reciprocal n hn)).val * unit ν ⌊a * (n : ℝ)⌋₊ ≤ D := by
  obtain ⟨C,hC,h⟩ := probe_bound hν hS hp
  let U := max 1 Critical.slidingConstant * max 1 ((2/a)^3)
  have hU : 0 < U := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..))
    (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  refine ⟨Real.sqrt (U*C), Real.sqrt_pos.mpr (mul_pos hU hC), ?_⟩
  filter_upwards [h, (floor_large tendsto_id ha).eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/a)] with n h₁ h₂ h₃ hn
  let r := ⌊a * (n:ℝ)⌋₊
  have hr : 0 < r := h₂
  have hq : (n:ℝ)/r ≤ 2/a := by
    have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
    rw [div_le_div_iff₀ hr' ha]
    have hf : a * (n:ℝ) < r + 1 := Nat.lt_floor_add_one _
    have he := (div_le_iff₀ ha).mp h₃
    linarith only [hf,he]
  have hw := (density_le hν hn hr).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (pow_le_pow_left₀ (by positivity) hq 3))
      (le_trans zero_le_one (le_max_left (1:ℝ) _)))
      (Threshold.boxDensity_pos hν hn).le)
  let z := (probeUnit ν S p (reciprocal n hn)).val
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, unit, Real.sq_sqrt (Threshold.boxDensity_pos hν hr).le]
  exact (mul_le_mul_of_nonneg_left hw (sq_nonneg z)).trans
    ((mul_left_comm (z^2) U _).le.trans (mul_le_mul_of_nonneg_left (h₁ hn) hU.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
