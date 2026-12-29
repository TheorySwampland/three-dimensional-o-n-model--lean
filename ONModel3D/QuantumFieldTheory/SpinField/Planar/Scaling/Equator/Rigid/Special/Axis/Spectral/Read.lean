module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Jet
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! # Frequency representatives of the real even window and its first jet -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

open Poisson
open scoped ContDiff ComplexConjugate

variable {g : ℝ → ℝ}

theorem jet_apply (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ δ > (0:ℝ), ∀ a, |a| < δ → ∀ s, ⇑(profile q (jet q g 0 0) a s) =ᵐ[weight q]
      fun x => Real.exp (q*s/2) • transform (squeeze q a g) (Real.exp s*x) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (q/2)
  have hk' : q < 2*(k:ℝ) := by linarith only [hk]
  obtain ⟨δ,hδ,C,hC,h⟩ := jets q hg hc k
  refine ⟨δ,hδ,fun a ha s => ?_⟩
  have hz := h 0 0 (by simp) a ha
  have ht : Continuous (jet q g 0 0 a) :=
    continuous_iff_continuousAt.mpr fun t => (hz t).1.comp
      (show ContinuousAt (fun y => (a,y)) t by fun_prop)
  filter_upwards [Lp.coeFn_smul (Real.exp (q*s/2)) (spectral q (jet q g 0 0 a) s),
    log_apply hq hk' _ ht (fun t => (hz t).2.1) s,positive q] with x hx hy hp
  rw [profile,hx,Pi.smul_apply,hy,jet_zero,Real.exp_add,Real.exp_log hp]

private theorem jet_conj (q : ℝ) (he : ∀ x, g (-x) = g x) (j : ℕ) (s : ℝ) :
    star (jet q g 0 j 0 s) = jet q g 0 j 0 s := by
  induction j generalizing s with
  | zero =>
    rw [jet_zero,Poisson.squeeze_zero,Complex.star_def,transform,← integral_conj]
    let F (x : ℝ) := (g x : ℂ) * Complex.exp (Complex.I * (Real.exp s:ℂ) * x)
    refine (integral_congr_ae ?_).trans (integral_neg_eq_self F volume)
    filter_upwards with x
    rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,map_mul,
      Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal]
    unfold F
    rw [he,Complex.ofReal_neg,mul_neg,neg_mul,neg_mul]
  | succ j ih =>
    have hf : (fun t => star (jet q g 0 j 0 t)) = jet q g 0 j 0 := funext ih
    rw [jet_step,← deriv.star,hf]

theorem jet_real (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : ∀ x, g (-x) = g x) :
    ∀ᵐ x ∂weight q, (profile q (jet q g 0 0) 0 0 x).im = 0 ∧
      (profile q (jet q g 0 1) 0 0 x).im = 0 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (q/2)
  have hk' : q < 2*(k:ℝ) := by linarith only [hk]
  obtain ⟨δ,hδ,C,hC,h⟩ := jets q hg hc k
  have hi (j : ℕ) (hj : j ≤ 2) :
      ∀ᵐ x ∂weight q, (profile q (jet q g 0 j) 0 0 x).im = 0 := by
    have hz := h 0 j (by simpa using hj) 0 (by simpa using hδ)
    have ht : Continuous (jet q g 0 j 0) :=
      continuous_iff_continuousAt.mpr fun t => (hz t).1.comp
        (show ContinuousAt (fun y => ((0:ℝ),y)) t by fun_prop)
    simp only [profile,mul_zero,zero_div,Real.exp_zero,one_smul]
    filter_upwards [log_apply hq hk' _ ht (fun t => (hz t).2.1) 0] with x hx
    rw [hx]
    exact Complex.conj_eq_iff_im.mp (jet_conj q he j _)
  exact (hi 0 (by simp)).and (hi 1 (by simp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
