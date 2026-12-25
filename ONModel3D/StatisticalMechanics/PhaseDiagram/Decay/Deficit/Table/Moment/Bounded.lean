module

public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.MeasureTheory.Integral.Prod

/-! Bounded measurable functions, the class in which all conditional means of
non-gaussianity/positive/polynomial.md are taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment

open Finset

open MeasureTheory ProbabilityTheory

variable {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- A bounded measurable real function. -/
structure Bounded (f : X → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C, ∀ x, |f x| ≤ C

namespace Bounded

variable {f g : X → ℝ}

theorem const (c : ℝ) : Bounded fun _ : X => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem add (hf : Bounded f) (hg : Bounded g) : Bounded fun x => f x + g x := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  exact ⟨hf.meas.add hg.meas, C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem mul (hf : Bounded f) (hg : Bounded g) : Bounded fun x => f x * g x := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  exact ⟨hf.meas.mul hg.meas, C * D, fun x => (abs_mul _ _).le.trans
    (mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x)))⟩

theorem const_mul (c : ℝ) (hf : Bounded f) : Bounded fun x => c * f x := (const c).mul hf

theorem mul_const (hf : Bounded f) (c : ℝ) : Bounded fun x => f x * c := hf.mul (const c)

theorem div_const (hf : Bounded f) (c : ℝ) : Bounded fun x => f x / c := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

theorem neg (hf : Bounded f) : Bounded fun x => -f x := by simpa using hf.const_mul (-1)

theorem sub (hf : Bounded f) (hg : Bounded g) : Bounded fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem abs (hf : Bounded f) : Bounded fun x => |f x| := by
  obtain ⟨C, hC⟩ := hf.bound
  exact ⟨by simpa only [← Real.norm_eq_abs] using hf.meas.norm, C, fun x => by rw [abs_abs]; exact hC x⟩

theorem pow (hf : Bounded f) (n : ℕ) : Bounded fun x => f x ^ n := by
  induction n with
  | zero => simpa using const (X := X) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum (s : Finset ι) {f : ι → X → ℝ} (h : ∀ i, Bounded (f i)) :
    Bounded fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) 0
  | insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

theorem prod (s : Finset ι) {f : ι → X → ℝ} (h : ∀ i, Bounded (f i)) :
    Bounded fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) 1
  | insert i s hi ih => simpa only [prod_insert hi] using (h i).mul ih

theorem comp {h : Y → X} (hf : Bounded f) (hh : Measurable h) : Bounded fun y => f (h y) :=
  ⟨hf.meas.comp hh, hf.bound.choose, fun y => hf.bound.choose_spec (h y)⟩

theorem indicator (hf : Bounded f) {s : Set X} (hs : MeasurableSet s) :
    Bounded (s.indicator f) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨hf.meas.indicator hs, C, fun x => ?_⟩
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h]; exact hC x
  · rw [Set.indicator_of_notMem h, abs_zero]; exact (abs_nonneg _).trans (hC x)

theorem integrable (hf : Bounded f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bound
  exact Integrable.of_bound hf.meas.aestronglyMeasurable C (ae_of_all _ hC)

/-- The conditional mean of a bounded measurable function. -/
theorem kernel {f : X × Y → ℝ} (hf : Bounded f) (κ : Kernel X Y) [IsMarkovKernel κ] :
    Bounded fun x => ∫ y, f (x, y) ∂κ x := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨(hf.meas.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable, C,
    fun x => ?_⟩
  have h : ∀ y, ‖f (x, y)‖ ≤ C := fun y => (Real.norm_eq_abs _).le.trans (hC (x, y))
  simpa using norm_integral_le_of_norm_le_const (μ := κ x) (ae_of_all _ h)

end Bounded

/-- Powers of a mean are at most the mean of the powers. -/
theorem pow_integral_le {f : X → ℝ} (hf : Bounded f) (h0 : ∀ x, 0 ≤ f x) (μ : Measure X)
    [IsProbabilityMeasure μ] (n : ℕ) : (∫ x, f x ∂μ) ^ n ≤ ∫ x, f x ^ n ∂μ :=
  (convexOn_pow n).map_integral_le (continuous_pow n).continuousOn isClosed_Ici
    (ae_of_all _ h0) (hf.integrable μ) ((hf.pow n).integrable μ)

/-- The mean of a product at two independent points. -/
theorem integral_pair_mul (f g : X → ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∫ z : X × X, f z.1 * g z.2 ∂μ.prod μ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ :=
  integral_prod_mul f g

theorem integral_pair_fst (f : X → ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∫ z : X × X, f z.1 ∂μ.prod μ = ∫ x, f x ∂μ := by
  simpa using integral_pair_mul f (fun _ => 1) μ

theorem integral_pair_snd (f : X → ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∫ z : X × X, f z.2 ∂μ.prod μ = ∫ x, f x ∂μ := by
  simpa using integral_pair_mul (fun _ => 1) f μ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment
end
