module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.EvenMoment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! On an imaginary radius the even part of the Taylor series of the
characteristic function is the positive cosh integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open Filter Set MeasureTheory Complex Metric
open scoped Topology

variable {s : ℝ} {F : ℂ → ℂ} {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem taylor_even (hd : DifferentiableOn ℂ F (ball 0 s)) {z : ℂ} (hz : ‖z‖ < s) :
    HasSum (fun m : ℕ => ((2*m).factorial : ℂ)⁻¹ *
      (z^(2*m) * iteratedDeriv (2*m) F 0)) ((F z + F (-z))/2) := by
  let v (t : ℂ) (n : ℕ) := (n.factorial : ℂ)⁻¹ * (t^n * iteratedDeriv n F 0)
  have hv (t : ℂ) (ht : ‖t‖ < s) : HasSum (v t) (F t) := by
    have hm : t ∈ ball (0:ℂ) s := by simpa using ht
    simpa only [sub_zero,smul_eq_mul,v] using Complex.hasSum_taylorSeries_on_ball hd hm
  let a (n : ℕ) := (v z n + v (-z) n)/2
  have ha : HasSum a ((F z + F (-z))/2) :=
    ((hv z hz).add (hv (-z) (by simpa using hz))).div_const 2
  have hin : Function.Injective (fun n : ℕ => 2*n) := by
    intro n k h
    change 2*n = 2*k at h
    omega
  have hodd (n : ℕ) (hn : n ∉ range (fun k : ℕ => 2*k)) : a n = 0 := by
    have h : Odd n := Nat.not_even_iff_odd.mp (by
      rintro ⟨k,hk⟩
      exact hn ⟨k,by change 2*k = n; omega⟩)
    simp [a,v,h.neg_pow]
  apply ((hin.hasSum_iff hodd).mpr ha).congr_fun
  intro m
  simp only [Function.comp_apply,a,v,(even_two_mul m).neg_pow]
  ring

theorem taylor_cosh (hd : DifferentiableOn ℂ F (ball 0 s))
    (he : (fun x : ℝ => F x) =ᶠ[𝓝 0] charFun μ) {r : ℝ} (hr : |r| < s) :
    HasSum (fun m : ℕ => ∫ x : ℝ, (r*x)^(2*m) / ((2*m).factorial : ℝ) ∂μ)
      ((F (r*I) + F (-(r*I)))/2).re := by
  have hs := (abs_nonneg _).trans_lt hr
  have ha := hd.analyticAt (ball_mem_nhds _ hs)
  have hz : ‖(r:ℂ)*I‖ < s := by simpa [norm_mul] using hr
  apply (Complex.reCLM.hasSum (taylor_even hd hz)).congr_fun
  intro m
  have hm := even_moments ha he m
  have h₀ := (real_jet ha he (2*m)).2.eq_of_nhds
  change iteratedDeriv (2*m) F ((0:ℝ):ℂ) = iteratedDeriv (2*m) (charFun μ) 0 at h₀
  rw [ofReal_zero,iteratedDeriv_charFun_zero hm] at h₀
  let S := ∫ x : ℝ, x^(2*m) ∂μ
  have hI : ((r:ℂ)*I)^(2*m) * (I^(2*m) * (S:ℂ)) = (r:ℂ)^(2*m) * (S:ℂ) := by
    rw [← mul_assoc,← mul_pow,mul_assoc,I_mul_I,mul_neg_one,(even_two_mul m).neg_pow]
  rw [h₀,hI]
  simp only [mul_pow,integral_div,integral_const_mul]
  change r^(2*m) * S / ((2*m).factorial : ℝ) =
    (((2*m).factorial : ℂ)⁻¹ * ((r:ℂ)^(2*m) * (S:ℂ))).re
  rw [← ofReal_pow,← ofReal_mul,← ofReal_natCast,← ofReal_inv,← ofReal_mul,ofReal_re]
  ring

theorem cosh_integral (hd : DifferentiableOn ℂ F (ball 0 s))
    (he : (fun x : ℝ => F x) =ᶠ[𝓝 0] charFun μ) {r : ℝ} (hr : |r| < s) :
    Integrable (fun x => Real.cosh (r*x)) μ ∧
      (∫ x, Real.cosh (r*x) ∂μ) = ((F (r*I) + F (-(r*I)))/2).re := by
  let u (m : ℕ) (x : ℝ) := (r*x)^(2*m) / ((2*m).factorial : ℝ)
  have hs := (abs_nonneg _).trans_lt hr
  have ha := hd.analyticAt (ball_mem_nhds _ hs)
  have h (m : ℕ) : Integrable (u m) μ := by
    have hi := ((even_integrable (even_moments ha he m)).const_mul
      (r^(2*m))).div_const ((2*m).factorial : ℝ)
    unfold u
    simpa only [mul_pow] using hi
  have hn (m : ℕ) (x : ℝ) : 0 ≤ u m x :=
    div_nonneg ((even_two_mul m).pow_nonneg _) (by positivity)
  have hS : HasSum (fun m => ∫ x, u m x ∂μ) ((F (r*I) + F (-(r*I)))/2).re :=
    taylor_cosh hd he hr
  have hP (x : ℝ) : HasSum (fun m => u m x) (Real.cosh (r*x)) := Real.hasSum_cosh _
  have hi : Integrable (fun x => Real.cosh (r*x)) μ := by
    apply (fatou_bound (l := atTop) (C := ((F (r*I) + F (-(r*I)))/2).re)
      (u := fun n x => ∑ m ∈ Finset.range n, u m x)
      (fun n => integrable_finsetSum _ fun m _ => h m)
      (fun n x => Finset.sum_nonneg fun m _ => hn m x) (by fun_prop)
      (fun x => (hP x).tendsto_sum_nat) _).1
    refine Eventually.of_forall fun n => ?_
    rw [integral_finsetSum _ (fun m _ => h m),← hS.tsum_eq]
    exact hS.summable.sum_le_tsum _ (fun m _ => integral_nonneg (hn m))
  have ht := hasSum_integral_of_summable_integral_norm h (by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _ _)] using hS.summable)
  simp_rw [show ∀ x, (∑' m, u m x) = Real.cosh (r*x) from fun x => (hP x).tsum_eq] at ht
  exact ⟨hi,ht.unique hS⟩

theorem cosh_bound (hd : DifferentiableOn ℂ F (ball 0 s))
    (he : (fun x : ℝ => F x) =ᶠ[𝓝 0] charFun μ) {r C : ℝ} (hr : |r| < s)
    (hb : ∀ z : ℂ, ‖z‖ ≤ |r| → ‖F z‖ ≤ C) :
    Integrable (fun x => Real.cosh (r*x)) μ ∧ (∫ x, Real.cosh (r*x) ∂μ) ≤ C := by
  obtain ⟨hi,h⟩ := cosh_integral hd he hr
  refine ⟨hi,h.trans_le ((re_le_norm _).trans ?_)⟩
  rw [norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (norm_add_le ..).trans
  rw [mul_two]
  exact add_le_add (hb _ (by simp)) (hb _ (by simp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
