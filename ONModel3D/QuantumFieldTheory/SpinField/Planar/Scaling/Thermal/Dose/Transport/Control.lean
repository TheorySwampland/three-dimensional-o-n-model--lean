module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

/-! Uniform root comparisons from the one-step thermal and magnetic
information. Only a lower susceptibility power of one quarter is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Critical Filter MeasureTheory NonGaussian
open NonGaussian.Threshold (boxDensity boxSum_pos boxDensity_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {s : Set ℝ} {a c d : ℝ}

private theorem p_bound
    (hd : d ≤ a) (hc : 0 < c)
    (h : ∀ r m : ℕ, 0 < r → r ≤ m →
      c * ((r:ℝ)/m)^d * Unit.p ν r ≤ Unit.p ν m)
    (r m : ℕ) (hr : 0 < r) (hm : r ≤ m) :
    Unit.p ν r ≤ c⁻¹ * mark m a r * Unit.p ν m := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hm' := hr'.trans_le (Nat.cast_le.mpr hm)
  have h' := h r m hr hm
  rw [show (r:ℝ) / m = ((m:ℝ) / r)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity),
    mul_right_comm, ← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h'
  rw [mark_rpow hr hm, mul_assoc,le_inv_mul_iff₀ hc]
  exact h'.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ((one_le_div hr').mpr (Nat.cast_le.mpr hm)) hd)
      (Unit.p_nonneg ν _))

private theorem density_bound (hν : IsFreeBoundaryState betaChi ν)
    (hd : 3 ≤ a + d) (hc : 0 < c)
    (h : ∀ r m : ℕ, 0 < r → r ≤ m →
      c * ((m:ℝ)/r)^d ≤ boxSum ν m / boxSum ν r)
    (r m : ℕ) (hr : 0 < r) (hm : r ≤ m) :
    boxDensity ν r ≤ c⁻¹ * mark m a r * boxDensity ν m := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hm' := hr'.trans_le (Nat.cast_le.mpr hm)
  have h' := (le_div_iff₀ (boxSum_pos hν _)).mp (h r m hr hm)
  have hpow := Real.rpow_le_rpow_of_exponent_le
    ((one_le_div hr').mpr (Nat.cast_le.mpr hm)) hd
  rw [Real.rpow_add (by positivity),show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    at hpow
  rw [boxDensity,boxDensity,mark_rpow hr hm,mul_assoc,le_inv_mul_iff₀ hc,
    ← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hs := mul_le_mul_of_nonneg_left hpow
    (mul_nonneg hc.le (boxSum_pos hν r).le)
  have h₁ := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ ((m:ℝ)/r)^a)
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at hs
  exact hs.trans ((show
    c * boxSum ν r * (((m:ℝ)/r)^a * ((m:ℝ)/r)^d) * (r:ℝ)^3 =
      ((m:ℝ)/r)^a * (c * ((m:ℝ)/r)^d * boxSum ν r) * (r:ℝ)^3 by ring).le.trans
        (mul_le_mul_of_nonneg_right h₁ (by positivity)))

theorem control_of_growth (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s)
    (he : ∀ e ∈ s, e < 11/4) (hc : 0 < c) (hd : 1/4 ≤ d)
    (h : ∀ r m : ℕ, 0 < r → r ≤ m →
      c * ((m:ℝ)/r)^d ≤ boxSum ν m / boxSum ν r) :
    ∃ C, Control ν (11/4) C := by
  obtain ⟨b,z,_,hb,hz,hp⟩ := hs.lower_power hν hS hf he
  let C := max 1 (max z⁻¹ c⁻¹)
  refine ⟨C,le_max_left ..,?_,?_⟩
  · intro l m hl hm
    refine (p_bound hb.le hz hp _ _ hl hm).trans ?_
    have hle : z⁻¹ ≤ C := (le_max_left ..).trans (le_max_right ..)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le) (Unit.p_nonneg ν _)
  · intro l m hl hm
    refine (density_bound hν (by linarith only [hd] : 3 ≤ 11/4+d) hc h _ _ hl hm).trans ?_
    have hle : c⁻¹ ≤ C := (le_max_right ..).trans (le_max_right ..)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le) (boxDensity_pos hν (hl.trans_le hm)).le

theorem control_of_axis (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s)
    (he : ∀ e ∈ s, e < 11/4) (hc : 0 < c)
    (h : ∀ᶠ j : ℕ in atTop, c * Charge.mass ν (2^j) ≤
      ((2 : ℝ)^j)^3 * Charge.axial ν (2^j)) :
    ∃ C, Control ν (11/4) C := by
  obtain ⟨η,b,_,hη,_,hb,_,hg⟩ := Record.Axis.powers_of_charge_axis hν hc h
  exact control_of_growth hν hS hf hs he hb
    (by linarith only [hη] : 1/4 ≤ 3/2+η) (fun i j hi hj => (hg i j hi hj).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
