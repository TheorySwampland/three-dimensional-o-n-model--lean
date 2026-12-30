module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The two magnetic arms of a distant dipole cost at most a fixed multiple of its own mean. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

theorem level_compare (hb : β ∈ Set.Ioc 0 betaChi) (hn : 1 ≤ n)
    (hr : n ≤ r) (hu : r ≤ k*n) :
    level β n ^ 2 ≤ (k:ℝ)^3 * level β r ^ 2 := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (hn.trans hr)
  rw [level_sq hb,level_sq hb]
  refine (div_le_div_of_nonneg_right (Length.mono hb hr) (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (r:ℝ)^3 ≤ (k:ℝ)^3 * (n:ℝ)^3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hr'.le (by exact_mod_cast hu) _
  exact (mul_le_mul_of_nonneg_left he (Length.positive hb r).le).trans_eq (by ring)

/-- The row can vary with the width. Only a cutoff on the outer mass scale is imposed. -/
theorem denominator :
    ∃ t : ℕ, 2 ≤ t ∧ ∃ D > (0:ℝ), ∀ β μ, Row β μ → ∀ T : ℕ, t ≤ T →
      ((1024*T:ℕ):ℝ) * m β ≤ 1 → ∀ a ∈ box (1024*T), ∀ b ∈ box (1024*T),
      0 < readCharge μ (dipole a b) ∧ reach β T ^ 2 ≤ D * readCharge μ (dipole a b) := by
  obtain ⟨t,ht,c,hc,hd⟩ := Panel.lower_bound
  obtain ⟨A,hA,ha⟩ := Infrared.Endpoint.arm_level Current.bounded_twist
  have hA' := zero_lt_one.trans_le hA
  refine ⟨t,ht,A^2 * (1024:ℝ)^3 / c,by positivity,?_⟩
  intro β μ hμ T hT hm a hx b hy
  have hb := Length.in_band hμ.band
  have hR := level_pos hb (by omega : 1 ≤ 1024*T)
  have hL : c * level β (1024*T)^2 ≤ readCharge μ (dipole a b) := by
    have h := hd β μ hμ (1024*T) (by omega) hm (⟨a,hx⟩,⟨b,hy⟩)
    rw [Panel.normalized,pow_one,le_div_iff₀ (sq_pos_of_pos hR)] at h
    exact h
  have hh := pow_le_pow_left₀ (reach_nonneg hμ.pos.le _) (ha β hb T (by omega)) 2
  rw [mul_pow] at hh
  refine ⟨lt_of_lt_of_le (by positivity) hL,hh.trans ?_⟩
  have hv := level_compare hb (by omega : 1 ≤ T) (by omega : T ≤ 1024*T)
    (le_rfl : 1024*T ≤ 1024*T)
  push_cast at hv
  refine (mul_le_mul_of_nonneg_left hv (sq_nonneg A)).trans ?_
  exact (le_of_eq (by field_simp)).trans (mul_le_mul_of_nonneg_left hL (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
