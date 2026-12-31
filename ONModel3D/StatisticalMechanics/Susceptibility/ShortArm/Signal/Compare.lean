module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal.Axis
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal.Size
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Denominator.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response.Result
import Mathlib.Tactic

/-! Julia comparison along two causal directions. The perturbed
Hessian only pays for the total source mass, while the unperturbed
Hessian retains the axial two-point kernel. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal

open LeeYang MeasureTheory
open Response (Z avg curve)

variable {I : Type*} [Fintype I] {N : ℕ+} {a j k : Fin N} {H : (I → Spin N) → ℝ}

variable {u v : Axis I N → ℝ} {d : I → ℝ} {f : (I → Spin N) → ℂ}

theorem site_bound [DecidableEq I] (had : Admits a H) (hu : u ∈ causal I a)
    (hv : v ∈ causal I a) (he : u+v = beam d a) (hd : ∀ i, 0 ≤ d i)
    (hf : signal a (u-v) = f) (hi : ∀ σ, |(f σ).im| ≤ 1/4)
    (x : I) (haj : a ≠ j) {s : ℝ} (hs : |s| ≤ 1) :
    ‖avg H f (signal a (Beam.site x a j s)) - avg H 0 (signal a (Beam.site x a j s))‖ ^ 2 ≤
      12 * (∑ i, d i) * ∑ i, d i * mean H (fun σ => bias x a σ * bias i a σ) := by
  have hc : Continuous f := hf ▸ continuous_signal a (u-v)
  have hZ : Z H (signal a (u-v)) ≠ 0 := by rw [hf]; exact Denominator.nonzero had.1 hc hi
  have hw := Beam.site_causal x haj hs
  have hb := Response.compare had hu hv hw hZ
  have hz := Response.curve_zero_nonneg had hu hv hw
  rw [he,hf] at hb
  rw [he] at hz
  refine hb.trans ((mul_le_mul_of_nonneg_left (Denominator.curve_le had.1 hc hi
    (continuous_signal a _) (continuous_signal a _) (Finset.sum_nonneg fun i _ => hd i)
    (norm_site x haj hs) (norm_beam a hd)) hz).trans_eq ?_)
  rw [initial had haj,mean_terms had.1,mul_comm]

theorem site_change [DecidableEq I] (hH : Continuous H) (hf : Continuous f)
    (x : I) (haj : a ≠ j) (s : ℝ) :
    avg H f (signal a (Beam.site x a j s)) - avg H 0 (signal a (Beam.site x a j s)) =
      -Complex.I * (avg H f (fun σ => (bias x a σ : ℂ)) - (mean H (bias x a) : ℂ)) +
        s * (avg H f (fun σ => (bias x j σ : ℂ)) - (mean H (bias x j) : ℂ)) := by
  have hx := (Complex.continuous_ofReal.comp (continuous_bias x a)).const_mul (-Complex.I)
  have hy := (Complex.continuous_ofReal.comp (continuous_bias x j)).const_mul (s : ℂ)
  simp only [Function.comp_apply] at hx hy
  rw [show signal a (Beam.site x a j s) = _ from funext (Beam.signal_site x haj s),
    Denominator.avg_add hH hf hx hy,Denominator.avg_add (f := 0) hH continuous_const hx hy]
  simp only [Denominator.avg_smul,Denominator.avg_zero]
  ring

private theorem split_norm {A B : ℂ} {C : ℝ} (hp : ‖A+(1:ℂ)*B‖^2 ≤ C)
    (hm : ‖A+(-1:ℂ)*B‖^2 ≤ C) : ‖A‖ ^ 2 ≤ C ∧ ‖B‖ ^ 2 ≤ C := by
  rw [one_mul] at hp
  rw [neg_one_mul,← sub_eq_add_neg] at hm
  have h := parallelogram_law_with_norm ℝ A B
  constructor <;> linarith only [h,hp,hm,sq_nonneg ‖A‖,sq_nonneg ‖B‖]

theorem coordinate (had : Admits a H) (hu : u ∈ causal I a)
    (hv : v ∈ causal I a) (he : u+v = beam d a) (hd : ∀ i, 0 ≤ d i)
    (hf : signal a (u-v) = f) (hi : ∀ σ, |(f σ).im| ≤ 1/4)
    (x : I) (haj : a ≠ j) (k : Fin N) :
    ‖avg H f (fun σ => (bias x k σ : ℂ)) - (mean H (bias x k) : ℂ)‖ ^ 2 ≤
      12 * (∑ i, d i) * ∑ i, d i * mean H (fun σ => bias x a σ * bias i a σ) := by
  classical
  have hc : Continuous f := hf ▸ continuous_signal a (u-v)
  have both {l : Fin N} (hl : a ≠ l) := by
    have hp := site_bound had hu hv he hd hf hi x hl (s := 1) (by norm_num)
    have hm := site_bound had hu hv he hd hf hi x hl (s := -1) (by norm_num)
    rw [site_change had.1 hc x hl, Complex.ofReal_one] at hp
    rw [site_change had.1 hc x hl, Complex.ofReal_neg, Complex.ofReal_one] at hm
    exact split_norm hp hm
  rcases eq_or_ne a k with rfl | hne
  · simpa only [norm_mul,norm_neg,Complex.norm_I,one_mul] using (both haj).1
  exact (both hne).2

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal
