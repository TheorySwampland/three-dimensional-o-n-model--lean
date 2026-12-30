module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Base
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Unit
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free

/-! Work at the observation scale R while the heat is introduced at
a possibly much larger scale n. The magnetic unit is measured at R,
and so is the thermal size of a bond on a fixed smaller window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark

open Critical Finset Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Detect (Row prediction)
open Length.Weak (level level_sq)
open Insertion (Base centered)

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {K : ℕ}

theorem scale_bound (b : Base ν S hS f) (hK : 0 < K) :
    ∃ C > (0:ℝ), ∀ᶠ R : ℕ in atTop, ∀ hR : 0 < R, ∀ β μ, Row β μ → ∀ r : ℕ,
      1 ≤ r → r ≤ R → R ≤ K*r →
      (probeUnit ν S f (reciprocal R hR)).val^2 * level β r ^ 2 ≤ C := by
  obtain ⟨D,hD,hd⟩ := Exterior.Spin.probe_bound b.free hS b.nonzero
  refine ⟨(K:ℝ)^3 * D,by positivity,?_⟩
  filter_upwards [hd] with R h hR β μ hμ r hr hr' hk
  let z := (probeUnit ν S f (reciprocal R hR)).val
  have hb := Length.in_band hμ.band
  have hv : Length.X β R ≤ NonGaussian.boxSum ν R := by
    rw [(Insertion.Axis.critical_row b.free).state]
    exact sum_le_sum fun x _ => Threshold.free_twoPoint_mono hb.1.le hb.2 x
  have hn : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hu : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have he : level β r ^ 2 ≤ (K:ℝ)^3 * NonGaussian.Threshold.boxDensity ν R := by
    rw [level_sq hb,NonGaussian.Threshold.boxDensity]
    refine (div_le_div_of_nonneg_right ((Length.mono hb hr').trans hv)
      (pow_nonneg hu.le 3)).trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hw : (R:ℝ)^3 ≤ (K:ℝ)^3 * (r:ℝ)^3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hn.le (by exact_mod_cast hk) _
    exact (mul_le_mul_of_nonneg_left hw (NonGaussian.Threshold.boxSum_pos b.free _).le).trans_eq
      (by ring)
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg z)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h hR) (by positivity)

theorem factor_bound (b : Base ν S hS f) (hK : 0 < K) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ n R r : ℕ, 0 < r → r ≤ R → R ≤ K*r →
      (R:ℝ) ≤ κ*n → ∀ μ, Row (temperature betaChi (Unit.T ν) n 1) μ → ∀ j : Fin 3,
        prediction (temperature betaChi (Unit.T ν) n 1) (centered μ j) r ≤ C * Unit.p ν R := by
  obtain ⟨_,_,hU,hf⟩ := b.flow
  obtain ⟨B,κ,hB,hκ,_,hh⟩ := Insertion.bond_bound b.free b.nonzero b.recovers hU hf zero_le_one
  obtain ⟨a,D,ha,_,hD,hd⟩ := Insertion.unit_ratio b.free b.nonzero b.recovers
  have hD' := zero_lt_one.trans_le hD
  refine ⟨B * (D * (K:ℝ)^a),κ,by positivity,hκ,?_⟩
  intro n R r hr hr' hk hn μ hμ j
  have h : (r:ℝ) ≤ κ*n := (Nat.cast_le.mpr hr').trans hn
  refine (hh n 1 ⟨zero_le_one,le_rfl⟩ μ hμ j r hr h).trans ?_
  rw [mul_assoc B]
  refine mul_le_mul_of_nonneg_left ((hd r R hr hr').trans ?_) hB.le
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ?_ (by linarith only [ha])) hD'.le) (Unit.p_nonneg ..)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hr)]
  exact_mod_cast hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark
