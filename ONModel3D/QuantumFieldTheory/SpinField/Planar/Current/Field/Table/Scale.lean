module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Density

/-! The neutral charge away from the smaller cutoff is controlled by
the proposed amplitude bound on the dyadic prefix. The one-site
harmonic is estimated at the outer radius, before paying for the
smaller cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Decay (axis IsRecord)
open Charge.Tail (radius)
open Four (price)

variable {ν : State} {A c B h : ℝ}

def enlargement (A c : ℝ) (m : ℕ) := Real.sqrt (4/c + (A * ((2:ℝ)^m)^2)^2)

theorem enlargement_pos (A : ℝ) (hc : 0 < c) (m : ℕ) : 0 < enlargement A c m := by
  unfold enlargement
  positivity

theorem price_shift (hB : 1 ≤ B) (hr : ∀ j : ℕ, IsRecord (amplitude ν) 2 A (2^j))
    (i m : ℕ) :
    price ν B i ≤ A * ((2:ℝ)^m)^2 * price ν B (i+m) := by
  have ht := hr (i+m) (2^i) (one_le_pow₀ one_le_two)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Real.rpow_two,Nat.cast_pow,Nat.cast_pow,Nat.cast_two,pow_add,
    mul_div_cancel_left₀ _ (by positivity)] at ht
  exact (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hB)).trans_eq (by unfold price; ring)

theorem harmonic_price (hν : IsFreeBoundaryState betaChi ν)
    (hc : 0 < c) (hh : 0 < h) (j : ℕ)
    (hl : c * boxDensity ν (2^j) ≤ axial ν (2^j))
    (hm : magnet h ≤ Real.sqrt (boxDensity ν (2^j)))
    (hv : Real.sqrt (Charge.axial (state h) (2^j)) ≤ price ν B j) :
    harmonic h ^ 2 ≤ 4/c * price ν B j ^ 2 := by
  have hu := boxDensity_pos hν (by positivity : 0 < (2:ℕ)^j)
  have hk := Trail.axial_pos hν hh (2^j)
  have h₁ := pow_le_pow_left₀ (magnet_pos hh).le hm 2
  rw [Real.sq_sqrt hu.le] at h₁
  have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
  rw [Real.sq_sqrt hk.le] at h₂
  have ht := (harmonic_sq hν hh (2^j)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)) h₂ hk.le (by positivity))
  apply le_of_mul_le_mul_right _ (mul_pos hc hu)
  exact ((mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans ht).trans_eq (by field_simp)

theorem outer_charge (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h)
    (hc : 0 < c) (hB : 1 ≤ B) (hr : ∀ j : ℕ, IsRecord (amplitude ν) 2 A (2^j))
    (i m : ℕ) (hl : c * boxDensity ν (2^(i+m)) ≤ axial ν (2^(i+m)))
    (hm : magnet h ≤ Real.sqrt (boxDensity ν (2^(i+m))))
    (hv : ∀ d : ℕ, d ≤ i+m → Real.sqrt (Charge.axial (state h) (2^d)) ≤ price ν B d)
    (z : Site) (hz : 2^i ≤ radius z) :
    Charge.kernel (state h) z ≤ (enlargement A c m * price ν B (i+m))^2 := by
  have hu := harmonic_price hν hc hh (i+m) hl hm (hv _ le_rfl)
  have ht := (hv i (Nat.le_add_right ..)).trans (price_shift hB hr i m)
  have hk := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
  rw [Real.sq_sqrt (Trail.axial_pos hν hh _).le] at hk
  obtain ⟨a,ha⟩ := radius_coord z
  have he := ((sine_reading hh).le_coord z a).trans
    ((sine_reading hh).antitone (hz.trans_eq ha.symm))
  have hy := (mul_le_mul_of_nonneg_left he zero_le_two).trans
    ((sine_neutral hh (axis (2^i))).trans hk)
  refine (Trail.neutral_upper hh z).trans ((add_le_add hu hy).trans_eq ?_)
  rw [mul_pow (enlargement ..),enlargement,Real.sq_sqrt (by positivity)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
end
