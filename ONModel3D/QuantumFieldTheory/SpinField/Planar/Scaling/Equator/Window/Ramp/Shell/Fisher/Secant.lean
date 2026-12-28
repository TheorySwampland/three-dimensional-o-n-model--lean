module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Energy along simultaneous, nonuniform changes of the Gaussian
amplitudes. The secant formula uses the straight-line energy derivative
and remains continuous when some coordinates vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Filter Finset
open Stress.Fixed.Construction.Posterior.Precision
open scoped Topology


variable {Ω K : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [CompactSpace Ω] [OpensMeasurableSpace Ω] [Fintype K]
    {X : K → Ω → ℝ}

def draw (X : K → Ω → ℝ) (a : K → ℝ) (i : K) (ω : Ω) := a i * X i ω

def gradient (μ : ProbabilityMeasure Ω) (X : K → Ω → ℝ) (a : K → ℝ) (i : K) :=
  -a i * risk μ (draw X a) (X i)

def chord (a b : K → ℝ) (s : ℝ) (i : K) := a i + s * (b i - a i)

def average (μ : ProbabilityMeasure Ω) (X : K → Ω → ℝ) (a : K → ℝ) (i : K) (b : K → ℝ) :=
  ∫ s in (0:ℝ)..1, gradient μ X (chord a b s) i

variable (μ : ProbabilityMeasure Ω) (hX : ∀ i, Continuous (X i))


include hX in
theorem gradient_continuous (i : K) : Continuous fun a => gradient μ X a i := by
  have hr : Continuous fun a => risk μ (draw X a) (X i) :=
    continuous_risk μ (fun a j => continuous_const.mul (hX j))
      (fun j _ => (continuous_apply j).mul continuous_const) (hX i)
  exact (continuous_apply i).neg.mul hr

include hX in
theorem average_continuous (a : K → ℝ) (i : K) : Continuous (average μ X a i) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun b s => gradient μ X (chord a b s) i)
  have hc : Continuous (fun p : (K → ℝ) × ℝ => chord a p.1 p.2) := by
    unfold chord
    fun_prop
  exact (gradient_continuous μ hX i).comp hc

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
theorem average_self (X : K → Ω → ℝ) (a : K → ℝ) (i : K) :
    average μ X a i a = gradient μ X a i := by
  have he (s : ℝ) : chord a a s = a := funext fun j => by simp [chord]
  simp [average, he]

include hX in
private theorem derivative (a b : K → ℝ) (t : ℝ) :
    HasDerivAt (fun s => energy μ (draw X (chord a b s)))
      (∑ i, (b i - a i) * gradient μ X (chord a b t) i) t := by
  have h : Line (fun s => draw X (chord a b s)) (draw X (b - a)) := by
    constructor
    · intro i
      exact (continuous_const.add (continuous_fst.mul continuous_const)).mul
        ((hX i).comp continuous_snd)
    · exact fun i => continuous_const.mul (hX i)
    · intro r i ω
      simpa only [one_mul, draw, chord, Pi.sub_apply] using
        ((((hasDerivAt_id' r).mul_const (b i - a i)).const_add (a i)).mul_const (X i ω))

  convert h.energy_derivative μ t using 1
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have hd (x : K → ℝ) : draw X x i = fun y => x i * X i y := rfl
  simp only [gradient, hd, Pi.sub_apply, cov_const_mul_left, cov_const_mul_right,
    integral_const_mul, risk]
  ring

include hX in
theorem secant (a b : K → ℝ) :
    energy μ (draw X b) - energy μ (draw X a) =
      ∑ i, (b i - a i) * average μ X a i b := by
  have hi (i : K) : Continuous fun t => (b i - a i) * gradient μ X (chord a b t) i := by
    have hc : Continuous (chord a b) := by unfold chord; fun_prop
    exact continuous_const.mul ((gradient_continuous μ hX i).comp hc)
  have hc : Continuous fun t => energy μ (draw X (chord a b t)) :=
    continuous_iff_continuousAt.mpr fun t => (derivative μ hX a b t).continuousAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hc.continuousOn (fun t _ => derivative μ hX a b t)
      ((continuous_finsetSum _ (fun i _ => hi i)).intervalIntegrable _ _)
  have he₀ : chord a b 0 = a := funext fun i => by simp [chord]
  have he₁ : chord a b 1 = b := funext fun i => by simp [chord]
  rw [he₀, he₁, intervalIntegral.integral_finsetSum (fun i _ =>
    (hi i).intervalIntegrable _ _)] at he
  rw [← he]
  exact sum_congr rfl fun _ _ => intervalIntegral.integral_const_mul _ _


include hX in
theorem energy_continuous : Continuous fun a => energy μ (draw X a) := by
  have he : (fun a => energy μ (draw X a)) = fun a =>
      (∑ i, (a i - (0 : K → ℝ) i) * average μ X 0 i a) + energy μ (draw X 0) :=
    funext fun a => sub_eq_iff_eq_add.mp (secant μ hX 0 a)
  rw [he]
  exact (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).sub continuous_const).mul (average_continuous μ hX 0 i)).add
      continuous_const

include hX in
theorem energy_path {a : ℝ → K → ℝ} {v : K → ℝ} {t : ℝ}
    (ha : ∀ i, HasDerivAt (fun s => a s i) (v i) t) :
    HasDerivAt (fun s => energy μ (draw X (a s)))
      (∑ i, v i * gradient μ X (a t) i) t := by
  have hc : Tendsto a (𝓝[≠] t) (𝓝 (a t)) :=
    tendsto_pi_nhds.mpr fun i => (ha i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

  have h : Tendsto (fun s => ∑ i, slope (fun u => a u i) t s * average μ X (a t) i (a s))
      (𝓝[≠] t) (𝓝 (∑ i, v i * gradient μ X (a t) i)) := by
    apply tendsto_finsetSum
    intro i _
    have ht := (average_continuous μ hX (a t) i).continuousAt.tendsto.comp hc
    rw [average_self] at ht
    exact (ha i).tendsto_slope.mul ht
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine h.congr' (.of_forall fun s => ?_)
  simp only [slope_def_field, secant μ hX, sum_div]
  exact sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
