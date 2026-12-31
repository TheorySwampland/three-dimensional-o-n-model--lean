module

public import ONModel3D.StatisticalMechanics.Cylinder.Linear.Cosine
import Mathlib.Tactic

/-! Site reflection separates the real and imaginary parts of a complex
one-layer observation without a loss in the spectral bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Linear

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation
open FixedCenter.Large.Spectrum (step wind wind_neg)
open Concentration (Axis)
open scoped ComplexConjugate

variable {N : ℕ+} {T : Type} [AddCommGroup T] {p : Site →+ T}
  {d : Fin 3} {n : ℕ} [NeZero n] (A : Axis (step p) d n)

theorem harmonic_pair (k : ZMod n) (f : ZMod n → ℂ) :
    Complex.normSq (harmonic k f) + Complex.normSq (harmonic k fun a => f (-a)) =
      2 * (Complex.normSq (harmonic k fun a => (f a).re) +
        Complex.normSq (harmonic k fun a => (f a).im)) := by
  let R := harmonic k (fun a => (f a).re)
  let J := harmonic k (fun a => (f a).im)
  have h₁ : harmonic k f = R + J * Complex.I := by
    unfold R J harmonic
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_right_comm ((f a).im : ℂ), ← add_mul, Complex.re_add_im]
  have h₂ : conj (harmonic k fun a => f (-a)) = R - J * Complex.I := by
    unfold R J harmonic
    rw [← Equiv.sum_comp (Equiv.neg (ZMod n)) (fun a => f (-a) * wind k a), map_sum,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Equiv.neg_apply, neg_neg, map_mul, wind_neg, Complex.conj_conj,
      mul_right_comm ((f a).im : ℂ), ← sub_mul]
    congr 1
    apply Complex.ext <;> simp
  change _ = 2 * (Complex.normSq R + Complex.normSq J)
  rw [h₁, ← Complex.normSq_conj (harmonic k fun a => f (-a)), h₂]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im,
    Complex.sub_im, Complex.mul_I_re, Complex.mul_I_im]
  ring

variable {F : (T → Spin N) → ℂ}

theorem continuous_wave (hc : Continuous F) (k : ZMod n) : Continuous (wave A F k) :=
  Complex.continuous_normSq.comp (continuous_finsetSum _ fun a _ =>
    (continuous_sample A hc a).mul_const _)

variable [Fintype T]

theorem wave_split (β : ℝ) (e : Fin N) (h : ℝ)
    (hc : Continuous F) (hd : DependsOn F {x | A.coord x = 0}) (k : ZMod n) :
    (∫ σ, wave A F k σ ∂(fieldLaw β p e h).toMeasure) =
      (∫ σ, wave A (fun τ => (F τ).re) k σ ∂(fieldLaw β p e h).toMeasure) +
        ∫ σ, wave A (fun τ => (F τ).im) k σ ∂(fieldLaw β p e h).toMeasure := by
  let μ := (fieldLaw β p e h).toMeasure
  let R (σ : T → Spin N) := ((F σ).re : ℂ)
  let J (σ : T → Spin N) := ((F σ).im : ℂ)
  have hr : Continuous R := Complex.continuous_ofReal.comp (Complex.continuous_re.comp hc)
  have hj : Continuous J := Complex.continuous_ofReal.comp (Complex.continuous_im.comp hc)
  have hv : Continuous (fun σ : T → Spin N => σ ∘ reverse A) :=
    continuous_pi fun x => continuous_apply _
  have hs : (∫ σ, wave A F k (σ ∘ reverse A) ∂μ) = ∫ σ, wave A F k σ ∂μ := by
    simpa only [zero_add, Function.comp_def] using
      Face.integral_fieldLaw_affine p (reverse A) (Equiv.refl _) (preserves A) 0 β e h (wave A F k)
  have he (σ : T → Spin N) : wave A F k σ + wave A F k (σ ∘ reverse A) =
      2 * (wave A R k σ + wave A J k σ) := by
    simp only [wave, sample_reverse A hd]
    exact harmonic_pair k (fun a => sample A F a σ)
  have hi {G : (T → Spin N) → ℝ} (hg : Continuous G) : Integrable G μ :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw := continuous_wave A hc k
  have hi' : Integrable (fun σ => wave A F k (σ ∘ reverse A)) μ := hi (hw.comp hv)
  have hx : (∫ σ, wave A F k σ + wave A F k (σ ∘ reverse A) ∂μ) =
      ∫ σ, 2 * (wave A R k σ + wave A J k σ) ∂μ := integral_congr_ae (.of_forall he)
  rw [integral_add (hi hw) hi', hs, ← two_mul, integral_const_mul,
    integral_add (hi (continuous_wave A hr k)) (hi (continuous_wave A hj k))] at hx
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hx

theorem wave_le_zero {β : ℝ} (hn : Even n) (hβ : 0 ≤ β) (e : Fin N) (h : ℝ)
    (hc : Continuous F) (hd : DependsOn F {x | A.coord x = 0}) (k : ZMod n) :
    (∫ σ, wave A F k σ ∂(fieldLaw β p e h).toMeasure) ≤
      ∫ σ, wave A F 0 σ ∂(fieldLaw β p e h).toMeasure := by
  rw [wave_split A β e h hc hd, wave_split A β e h hc hd]
  exact add_le_add
    (real_wave_le A hn hβ e h (Complex.continuous_re.comp hc) (fun _ _ hx => congrArg Complex.re (hd hx)) k)
    (real_wave_le A hn hβ e h (Complex.continuous_im.comp hc) (fun _ _ hx => congrArg Complex.im (hd hx)) k)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Linear
end
