module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Cost

/-!
# Clock cost of the nearby exceptional marks

Transfer the intermediate time unit to a record at the outer scale.
Taking an N-th root of the endpoint count spends exactly 3/N of
the decay exponent. A fixed reserve of d steps changes the constant.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment

open MeasureTheory NonGaussian
open Bridge.Chain.Adaptive (Record)
open Qualification (amplitude amplitude_pos)
open Relative (duration)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ A : ℝ} {N k b t : ℕ}

theorem record_power (h : Record ν ρ A k) (hb : b+t = k) (N : ℕ) :
    ((2:ℝ)^k/2^b)^(3/(N:ℝ)) * duration ν ρ b ≤
      A * ((2:ℝ)^t)^(-(3-ρ-3/(N:ℝ))) * (((2:ℝ)^k)^3 * amplitude ν (2^k)) := by
  have hw := h.width b t hb
  have he : (2:ℝ)^k = 2^b * 2^t := by rw [←pow_add, hb]
  have ht : 0 < (2:ℝ)^t := by positivity
  have hp : ((2:ℝ)^t)^(-(3-ρ-3/(N:ℝ))) * ((2:ℝ)^t)^3 =
      ((2:ℝ)^t)^(3/(N:ℝ)) * ((2:ℝ)^t)^ρ := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_add ht, ← Real.rpow_add ht]
    push_cast
    congr 1
    ring
  rw [duration, he, mul_div_cancel_left₀ _ (by positivity), mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity))
    (by positivity)).trans_eq ?_
  linear_combination -A * ((2:ℝ)^b)^3 * amplitude ν (2^k) * hp

theorem power (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (hr : ρ < 3) (hA : 1 ≤ A)
    (hN : 1 ≤ N) (hg : 3/(N:ℝ) < 3-ρ) (d : ℕ) :
    ∃ C > (0:ℝ), ∀ k s : ℕ, d ≤ s → s ≤ k → Record ν ρ A k →
      let b := k-s+d
      ((2:ℝ)^k/2^b)^(3/(N:ℝ)) * duration ν ρ b ≤
        C * ((2:ℝ)^s)^(-(3-ρ-3/(N:ℝ))) * (((2:ℝ)^k)^3 * amplitude ν (2^k)) := by
  let γ := 3-ρ-3/(N:ℝ)
  have hγ : 0 < γ := sub_pos.mpr hg
  have ha := zero_lt_one.trans_le hA
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hbound : γ ≤ 3 := by
    have hq : 0 < 3-ρ := sub_pos.mpr hr
    exact (sub_le_self (3-ρ) (div_pos (by norm_num) hn).le).trans (sub_le_self _ hρ)
  have hcost : ((2:ℝ)^d)^γ ≤ ((2:ℝ)^d)^3 := by
    rw [← Real.rpow_natCast _ 3]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by simpa using hbound)
  refine ⟨A * ((2:ℝ)^d)^3, by positivity, ?_⟩
  intro v s hd hs hv b
  have hb : b+(s-d) = v := by unfold b; omega
  have he : ((2:ℝ)^(s-d))^(-γ) = ((2:ℝ)^d)^γ * ((2:ℝ)^s)^(-γ) := by
    have hl : (2:ℝ)^s = 2^d * 2^(s-d) := by rw [←pow_add, Nat.add_sub_of_le hd]
    rw [hl, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
      ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
  have hm := amplitude_pos hν (2^v)
  refine (record_power hv hb N).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  change A * ((2:ℝ)^(s-d))^(-γ) ≤ (A * ((2:ℝ)^d)^3) * ((2:ℝ)^s)^(-γ)
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost ha.le) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment
end
