module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Radial
import Mathlib.Tactic

/-! Projection of the root double label against the polynomial approximation of
the direction. Only the projection is determined here. No assumption on the
remaining part of the double label is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site}
  {M : SpinConfiguration N → Fin N → ℝ} {G : SpinConfiguration N → Fin N → Fin N → ℝ}
  {δ c : ℝ} {i j : Fin N}

open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Far (square square_nonneg)
open scoped ComplexConjugate

variable {X Y : SpinConfiguration N → ℂ} {a b : ℝ}

open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner point)

variable {l u : Fin 3 → ℝ} {ψ f : Space → ℝ} {L R : ℕ}

open Chain (sample newton)
open Duration (Window)

open Chain (coefficient)
open Metric

variable {w : Window} {p : ℕ}

variable {v r : ℝ}

open Weight (orders)

theorem substitute_pairing (X D : SpinConfiguration N → ℂ) (P : Polynomial ℝ) (a v : ℝ) :
    pairing ν D (fun σ => substitute v P (X σ)) / a =
      ∫ σ, ((D σ * conj (X σ ^ 2)).re / a / v) * P.eval (fraction v (X σ)) ∂ν.toMeasure := by
  rw [pairing, ← integral_div]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [substitute, map_mul, Complex.conj_ofReal, ← mul_assoc, Complex.re_mul_ofReal]
  ring

theorem substitute_limit (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hr : Chain.IsFree i j ν) (hf : Continuous f)
    (hL : 1 ≤ L) (hs : tsupport f ⊆ ball 0 L) (ho : (0 : Space) ∉ tsupport f)
    (hv : 0 < v) (he : pair f f = v) (hn : newton f 0 = v) (P : Polynomial ℝ) :
    Tendsto (fun R => pairing ν (label i j ν R) (fun σ => substitute v P (wave i j ν R L f σ)) /
      coefficient i j ν R) atTop (𝓝 (v * orders (Polynomial.X * P))) := by
  let W := fun R => wave i j ν R L f
  let T R σ := fraction v (W R σ)
  let A R σ := (label i j ν R σ * conj (W R σ ^ 2)).re / coefficient i j ν R / v
  have cT (R : ℕ) : Continuous (T R) := (continuous_fraction v).comp continuous_wave
  have cA (R : ℕ) : Continuous (A R) := by
    have hw : Continuous (W R) := continuous_wave
    have hd : Continuous (label i j ν R) := continuous_label
    exact ((Complex.continuous_re.comp (hd.mul
      (Complex.continuous_conj.comp (hw.pow 2)))).div_const _).div_const _
  have hm (p : ℕ) : Tendsto (fun R => ∫ σ, A R σ * T R σ ^ p ∂ν.toMeasure) atTop
      (𝓝 (v * ((p+2).factorial : ℝ))) := by
    have ht := (marked_limit hN h hij hq hr hf hL hs ho p).div_const (v * v ^ p)
    rw [he, hn, show ((p + 2).factorial : ℝ) * (v ^ p * v ^ 2) / (v * v ^ p) =
      v * ((p+2).factorial : ℝ) by field_simp] at ht
    refine ht.congr fun R => ?_
    rw [marked, ← integral_div, ← integral_div]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [A, T, fraction, W, div_pow]
    ring
  have ht := polynomial_limit ν cA cT hm P
  have he' : P.sum (fun p a => a * (v * ((p+2).factorial : ℝ))) =
      v * orders (Polynomial.X * P) := by
    rw [orders_shift, Polynomial.sum, Polynomial.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he'] at ht
  refine ht.congr fun R => ?_
  exact (substitute_pairing _ _ P _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
