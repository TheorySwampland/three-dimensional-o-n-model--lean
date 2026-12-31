module

public import ONModel3D.StatisticalMechanics.Cylinder.Linear.Layer
import Mathlib.Tactic

/-! The power of a one-dimensional Fourier reading of a real layer test
is maximal at zero frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Linear

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation
open FixedCenter.Large.Spectrum (step len wind wind_add wind_neg cosine sum_difference
  transform_le_zero)
open Concentration (Axis)
open scoped ComplexConjugate

variable {N : ℕ+} {T : Type} [AddCommGroup T] {p : Site →+ T}
  {d : Fin 3} {n : ℕ} [NeZero n] (A : Axis (step p) d n)

def harmonic (k : ZMod n) (f : ZMod n → ℂ) : ℂ := ∑ a, f a * wind k a

theorem real_square (k : ZMod n) (f : ZMod n → ℝ) :
    Complex.normSq (harmonic k fun a => f a) =
      ∑ a, ∑ b, f a * f b * cosine k (b-a) := by
  have he : ((Complex.normSq (harmonic k fun a => f a) : ℝ) : ℂ) =
      ∑ a, ∑ b, ((f a * f b : ℝ) : ℂ) * wind k (b-a) := by
    rw [← Complex.mul_conj, mul_comm, harmonic, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, Complex.conj_ofReal, sub_eq_add_neg, wind_add, wind_neg,
      Complex.ofReal_mul]
    ring
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul, cosine] using
    congrArg Complex.re he

variable [Fintype T] {β : ℝ} {F : (T → Spin N) → ℝ}

def wave (F : (T → Spin N) → ℂ) (k : ZMod n) (σ : T → Spin N) :=
  Complex.normSq (harmonic k (fun a => sample A F a σ))

theorem real_wave (β : ℝ) (e : Fin N) (h : ℝ) (hc : Continuous F) (k : ZMod n) :
    (∫ σ, wave A (fun τ => F τ) k σ ∂(fieldLaw β p e h).toMeasure) =
      (Fintype.card (ZMod n) : ℝ) * ∑ x, corr A β e h F x * cosine k x := by
  have he (σ : T → Spin N) : wave A (fun τ => F τ) k σ =
      ∑ a, ∑ b, sample A F a σ * sample A F b σ * cosine k (b-a) :=
    real_square k (fun a => sample A F a σ)
  have hi (a b : ZMod n) : Integrable (fun σ =>
      sample A F a σ * sample A F b σ * cosine k (b-a)) (fieldLaw β p e h).toMeasure :=
    (((continuous_sample A hc a).mul
      (continuous_sample A hc b)).mul_const _).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [he]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b,
    ← sum_difference (fun x => corr A β e h F x * cosine k x)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_mul_const, two A β e h hc]

theorem real_wave_le (hn : Even n) (hβ : 0 ≤ β) (e : Fin N) (h : ℝ) (hc : Continuous F)
    (hd : DependsOn F {x | A.coord x = 0}) (k : ZMod n) :
    (∫ σ, wave A (fun τ => F τ) k σ ∂(fieldLaw β p e h).toMeasure) ≤
      ∫ σ, wave A (fun τ => F τ) 0 σ ∂(fieldLaw β p e h).toMeasure := by
  obtain ⟨m, rfl⟩ := Concentration.even_len hn
  rw [real_wave A β e h hc, real_wave A β e h hc]
  exact mul_le_mul_of_nonneg_left
    (transform_le_zero (F := corr A β e h F) (hankel A hβ e h hc hd) (corr_neg A β e h hc) k)
    (Nat.cast_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Linear
end
