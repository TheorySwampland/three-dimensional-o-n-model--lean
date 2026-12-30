module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Estimate

/-! Clipping a continuous test with a given absolute moment produces a small first moment in the tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)

open Detect.Displacement.Posterior (normMoment)
open Moment (low tail low_continuous low_depends tail_continuous tail_depends)

variable {β H c T n N : ℝ} {l : Observable → ℝ} {X : Observable} {r p S : ℕ}

theorem prediction_le_high (β : ℝ) (r : ℕ) (hp : 0 < p) (hX : Continuous X) :
    prediction β X r ≤ high β p X r := by
  have hc := (continuous_update (β := β) (box (r-1)) hX).abs
  refine le_of_pow_le_pow_left₀ hp.ne' (high_nonneg ..) ?_
  rw [high_pow β hp,Detect.prediction]
  exact (convexOn_pow p).map_integral_le (continuous_pow _).continuousOn isClosed_Ici
    (ae_of_all _ fun _ => abs_nonneg _)
    ((IsBoundedObservable.of_continuous hc).integrable _)
    ((IsBoundedObservable.of_continuous (hc.pow _)).integrable _)

theorem strong_of_bounded (h : Bounded β l r N) (hp : 0 < p) (hN : 0 ≤ N) :
    Strong β p l r N :=
  fun X hX hd => (h X hX hd).trans
    (mul_le_mul_of_nonneg_left (prediction_le_high _ _ hp hX) hN)

theorem test_bound (hl : Reader β S l) (ht : Tested l r n)
    (hX : Continuous X) (hd : DependsOn X (box r : Set Site))
    (hc : 0 ≤ c) (hu : ∀ σ, |X σ| ≤ c) : |l X| ≤ c*n := by
  rcases hc.eq_or_lt with h | h
  · have he : (0:ℝ) • X = X := by
      funext σ
      rw [Pi.smul_apply,smul_eq_mul,zero_mul]
      exact (abs_nonpos_iff.mp ((hu σ).trans h.ge)).symm
    have hh := hl.smul 0 X hX
    rw [he,zero_mul] at hh
    rw [hh,abs_zero,← h,zero_mul]
  have hh := ht (c⁻¹ • X) (hX.const_smul _)
    (fun σ τ he => congrArg (c⁻¹ • ·) (hd he)) fun σ => by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h,mul_one]
      exact hu _
  rwa [hl.smul _ _ hX,abs_mul,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h] at hh

theorem clip_prices (hp : 1 ≤ p) (hr : 1 ≤ r) (hX : Continuous X) (hH : 0 ≤ H)
    (hT : 1 ≤ T) (hm : normMoment β r (p+1) X ≤ H^(p+1)) :
    T * prediction β (tail (T*H) X) r ≤ H ∧ high β (p+1) (tail (T*H) X) r ≤ H := by
  have hT₀ := zero_lt_one.trans_le hT
  let Y := tail (T*H) X
  have hy : Continuous Y := tail_continuous _ hX
  have hh : high β (p+1) Y r ≤ H := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero p) hH
    exact (high_wall (Nat.succ_pos p) hr hy).trans
      ((Moment.tail_moment β r (p+1) (by positivity : 0 ≤ T*H) hX).trans hm)
  refine ⟨?_,hh⟩
  rcases hH.eq_or_lt with h₀ | h₀
  · have hu := (prediction_le_high β r (Nat.succ_pos p) hy).trans hh
    exact (mul_le_mul_of_nonneg_left hu hT₀.le).trans_eq (by rw [← h₀,mul_zero])
  have ht : 0 < T*H := by positivity
  have hc (σ) : (T*H)^p * |Y σ| ≤ |X σ|^(p+1) := by
    by_cases hu : Y σ = 0
    · rw [hu,abs_zero,mul_zero]
      positivity
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ ht.le (Moment.active_tail ht.le hu) p)
      (Moment.tail_abs ht.le _ σ) (abs_nonneg _) (by positivity)
  have hi := (IsBoundedObservable.of_continuous hy.abs).integrable (freeCube β r)
  have hb := integral_mono (hi.const_mul ((T*H)^p))
    ((IsBoundedObservable.of_continuous (hX.abs.pow (p+1))).integrable _) hc
  rw [integral_const_mul,mul_pow] at hb
  have hh₁ := Detect.prediction_le_integral hr hy.measurable
    ((IsBoundedObservable.of_continuous hy).integrable (freeCube β r))
  apply le_of_mul_le_mul_left _ (pow_pos h₀ p)
  rw [← mul_assoc,mul_comm (H^p) T,← pow_succ]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_self_pow₀ hT (by omega : p ≠ 0))
    (pow_nonneg hH p)) hh₁ (Detect.prediction_nonneg ..) (by positivity)).trans (hb.trans hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate
