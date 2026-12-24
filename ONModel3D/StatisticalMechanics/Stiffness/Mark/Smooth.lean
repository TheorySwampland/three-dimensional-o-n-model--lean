module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Weight
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Partial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! The integral over one amplitude keeps the order of differentiability and
commutes with a step of an open path at another site,
continuity/scalar-variance/transport.md, section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function FixedCenter.Large.Wick

variable {V : Type*} [DecidableEq V]

theorem flux_eq_unit (i : V) (f : (V → ℝ) → ℝ) (a : V → ℝ) :
    flux i f a = ∫ s in (0:ℝ)..1, a i * f (update a i (s * a i)) := by
  have h := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
    (f := fun t => f (update a i t)) (a i)
  rw [zero_mul, one_mul] at h
  rw [intervalIntegral.integral_const_mul, h, flux]

theorem contDiff_flux [Fintype V] {n : ℕ} (i : V) {f : (V → ℝ) → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (flux i f) := by
  have hx (j : V) : ContDiff ℝ n fun p : (V → ℝ) × ℝ => p.1 j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) j).contDiff.comp contDiff_fst
  have h1 : ContDiff ℝ n fun p : (V → ℝ) × ℝ => update p.1 i (p.2 * p.1 i) := by
    refine contDiff_pi.mpr fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [update_self]
      exact contDiff_snd.mul (hx j)
    · simp only [update_of_ne hj]
      exact hx j
  have h2 : ContDiff ℝ (n : ℕ∞) fun p : (V → ℝ) × ℝ =>
      p.1 i * f (update p.1 i (p.2 * p.1 i)) :=
    (hx i).mul (hf.comp h1)
  have h3 := ContDiff.parametric_intervalIntegral (μ := MeasureTheory.volume) (a := 0) (b := 1) h2
  rw [show flux i f = _ from funext (flux_eq_unit i f)]
  exact h3

theorem flux_zero_of (i : V) (f : (V → ℝ) → ℝ) {a : V → ℝ} (h : a i = 0) : flux i f a = 0 := by
  rw [flux, h, intervalIntegral.integral_same]

theorem flux_add (i : V) {f g : (V → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a : V → ℝ) : flux i (fun a => f a + g a) a = flux i f a + flux i g a :=
  intervalIntegral.integral_add ((hf.comp (continuous_line i a)).intervalIntegrable _ _)
    ((hg.comp (continuous_line i a)).intervalIntegrable _ _)

theorem flux_const_mul (i : V) (c : ℝ) (f : (V → ℝ) → ℝ) (a : V → ℝ) :
    flux i (fun a => c * f a) a = c * flux i f a :=
  intervalIntegral.integral_const_mul _ _

theorem flux_sum {ι : Type*} (i : V) (s : Finset ι) {f : ι → (V → ℝ) → ℝ}
    (hf : ∀ k, Continuous (f k)) (a : V → ℝ) :
    flux i (fun a => ∑ k ∈ s, f k a) a = ∑ k ∈ s, flux i (f k) a :=
  intervalIntegral.integral_finsetSum fun k _ =>
    ((hf k).comp (continuous_line i a)).intervalIntegrable _ _

/-- Integrations in the amplitudes of two different sites commute. -/
theorem flux_sweep {i k : V} (hik : i ≠ k) {f : (V → ℝ) → ℝ} (hf : Continuous f) (a : V → ℝ) :
    flux k (sweep i f) a = sweep i (flux k f) a := by
  by_cases h : a k = 0
  · have h1 (t : ℝ) : flux k f (update a i t) = 0 :=
      flux_zero_of k f (by rw [update_of_ne hik.symm, h])
    rw [flux_zero_of k _ h, sweep]
    simp only [h1, intervalIntegral.integral_zero, mul_zero]
  · have h1 := congrFun (sweep_comm k i hf) a
    have h2 : sweep i (sweep k f) a = a k * sweep i (flux k f) a := by
      simp only [sweep, update_of_ne hik.symm, intervalIntegral.integral_const_mul, flux]
      ring
    rw [sweep_eq_flux, h2] at h1
    exact mul_left_cancel₀ h h1

/-- A continuously differentiable function from its value at zero amplitude. -/
theorem eq_flux_partial [Fintype V] {f : (V → ℝ) → ℝ} {D : (V → ℝ) → ℝ} (hD : Continuous D) (k : V)
    (hd : ∀ a, HasDerivAt (fun t => f (update a k t)) (D a) (a k)) (a : V → ℝ) :
    f a = f (update a k 0) + flux k D a := by
  have h (t : ℝ) : HasDerivAt (fun t => f (update a k t)) (D (update a k t)) t := by
    simpa only [update_idem, update_self] using hd (update a k t)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a k) (fun t _ => h t)
    ((hD.comp (continuous_line k a)).intervalIntegrable _ _)
  rw [update_eq_self] at h1
  rw [flux, h1]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
