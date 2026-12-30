module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Finish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bound on the whole real line. The growth constant can depend
on the row. Applying the same comparison to the reversed potential
removes this constant from both final inequalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed

open Filter Set MeasureTheory Real
open Equator.Loop.Time.Fixed (bounded line smooth_window)
open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {f g H Y : ℝ → ℝ} {K P Q α B C D R : ℝ}

private theorem upper (hK : 0 ≤ K) (hf : ∀ t, HasDerivAt f (g t) t)
    (hl : ∀ t, |f t| ≤ K*(1+|t|)) (hP : 0 ≤ P) (hQ : 0 < Q)
    (hd : ∀ t, |f t| ≤ P + Q*g t) (x : ℝ) : f x ≤ P := by
  have h : ∀ᶠ t in atTop, f t ≤ K*(1+t) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa only [abs_of_nonneg ht] using (le_abs_self _).trans (hl t)
  obtain ⟨A,_,ha⟩ := bounded hK (.of_forall hf) h hP hQ (.of_forall hd)
  by_contra! hx
  let r := (f x-P)/(2*Q)
  have hr : 0 < r := div_pos (sub_pos.mpr hx) (by positivity)
  have hr' : r * (2*Q) = f x-P := div_mul_cancel₀ _ (by positivity)
  obtain ⟨t,ht,ht₀,ht₁⟩ := (ha.and ((eventually_ge_atTop x).and
    (eventually_ge_atTop (x+(A-f x+1)/r)))).exists
  have hu : f x+r*(t-x) ≤ f t := by
    refine line (fun t _ => hf t) ?_ le_rfl ht₀
    intro y hy he
    have h₀ := (le_abs_self _).trans (hd y)
    apply lt_of_mul_lt_mul_left _ hQ.le
    linarith only [h₀,he,hr',hx,mul_nonneg hr.le (sub_nonneg.mpr hy)]
  have h₁ := (div_le_iff₀' hr).mp (le_sub_iff_add_le'.mpr ht₁)
  linarith only [h₁,hu,(le_abs_self _).trans ht]

theorem absolute (hK : 0 ≤ K) (hf : ∀ t, HasDerivAt f (g t) t)
    (hl : ∀ t, |f t| ≤ K*(1+|t|)) (hP : 0 ≤ P) (hQ : 0 < Q)
    (hd : ∀ t, |f t| ≤ P + Q*g t) (x : ℝ) : |f x| ≤ P := by
  have hr (t : ℝ) : HasDerivAt (fun u => -f (-u)) (g (-t)) t := by
    simpa only [Function.comp_def,Pi.neg_def,mul_neg,mul_one,neg_neg] using
      ((hf (-t)).comp t (hasDerivAt_id' t).neg).neg
  have h := upper hK hr (fun t => by simpa only [abs_neg] using hl (-t))
    hP hQ (fun t => by simpa only [abs_neg] using hd (-t)) (-x)
  rw [neg_neg] at h
  exact abs_le.mpr ⟨by linarith only [h],upper hK hf hl hP hQ hd x⟩

private theorem growth (ha : 0 < α) (hK : 0 ≤ K)
    (hh : ∀ t, Weighted α H t) (hl : ∀ t, |H t| ≤ K + K*|t|) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, |smooth α H t| ≤ A*(1+|t|) := by
  let J := ∫ v, timeKernel α v * (K+K*|v|)
  refine ⟨K+|J|,by positivity,fun t => ?_⟩
  have hi : Integrable fun v => timeKernel α v * (K+K*|v|) := by
    simpa only [Weighted,zero_add] using weighted_linear ha K K
  have hj := (kernel_integrable ha).mul_const (K*|t|)
  refine (abs_integral_le_integral_abs).trans ?_
  have hu := integral_mono (hh t).abs (hi.add hj) (by
    intro v
    simp only [Pi.add_apply]
    rw [abs_mul,abs_of_nonneg (timeKernel_nonneg ha _),← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (timeKernel_nonneg ha v)
    linarith only [hl (t+v),mul_le_mul_of_nonneg_left (abs_add_le t v) hK])
  simp only [Pi.add_apply] at hu
  rw [integral_add hi hj,integral_mul_const,kernel_mass ha,one_mul] at hu
  refine hu.trans ?_
  change J + K*|t| ≤ _
  linarith only [le_abs_self J,mul_nonneg (abs_nonneg J) (abs_nonneg t),hK]

theorem ceiling (ha : 0 < α) (hB : 0 ≤ B) (hC : 0 < C) (hD : 0 < D) (hR : 0 < R)
    (hm : Measurable Y) (hn : ∀ t, 0 ≤ Y t) (hy : ∀ t, Weighted α Y t)
    (hh : ∀ t, Weighted α H t) (hk : 0 ≤ K) (hl : ∀ t, |H t| ≤ K + K*|t|)
    (hd : ∀ t, HasDerivAt (smooth α H) (smooth α g t) t)
    (hu : ∀ t, smooth α Y t ≤ B + D*smooth α g t)
    (hw : ∀ t, |H t| ≤ C * (1 + ∫ u in -R..R, Y (t+u))) (s : ℝ) :
    |smooth α H s| ≤ C + (C*(2*R)*exp (α*R))*B := by
  obtain ⟨A,hA,hg⟩ := growth ha hk hh hl
  let T := C*(2*R)*exp (α*R)
  have ht : 0 < T := by unfold T; positivity
  refine absolute hA hd hg (by positivity) (Q := T*D) (by positivity) ?_ s
  intro t
  refine (smooth_window ha hR.le hC.le (hh t) (hy t) hm hn hw).trans ?_
  change C + T*smooth α Y t ≤ C+T*B + T*D*smooth α g t
  linarith only [mul_le_mul_of_nonneg_left (hu t) ht.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed
end
