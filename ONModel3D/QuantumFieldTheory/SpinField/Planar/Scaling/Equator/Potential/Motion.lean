module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Shoulder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Test
public import Mathlib.Order.Filter.Curry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Reassemble the two contacts after the same-sign force has been
subtracted. The correction only uses the radial speed and the two
delays. It contains no choice of the integration constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {f v : ℝ → ℝ} {C T : ℝ} {V : ℕ → ℝ → ℝ → ℝ} {t : ℕ → ℝ}

namespace Delay

/-- The uncorrected angular measurement shares its first label across
the entire radius experiment. -/
def front (D : Delay) (V : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (a s : ℝ) : ℝ :=
  ∫ u, V k (a + s) (a + (s + u)) ∂D.law.toMeasure

theorem front_measurable (D : Delay) (hv : ∀ k, Measurable (Function.uncurry (V k)))
    (k : ℕ) (a : ℝ) : StronglyMeasurable (D.front V k a) := by
  have hm : Measurable (fun z : ℝ × ℝ => V k (a + z.1) (a + (z.1 + z.2))) :=
    (hv k).comp (show Measurable (fun z : ℝ × ℝ => (a + z.1, a + (z.1 + z.2))) by fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right'

/-- First fix the aperture, then take the mesh limit, with both labels
ranging over a compact set. The bound is uniform in the time test. -/
theorem front_limit (D : Delay) (hv : ∀ k, Measurable (Function.uncurry (V k)))
    (h : Reads V t f) (hf : Continuous f) {ε : ℝ} (he : 0 < ε) (T : ℝ) :
    ∀ᶠ k in atTop, ∀ᶠ i in atTop, ∀ s ∈ Icc 0 T,
      ‖D.front V k (t i) s - (f s + D.average f s) / 2‖ ≤ ε := by
  filter_upwards [h (T + D.length) ε he] with k hk
  filter_upwards [hk] with i hi s hs
  let g (u : ℝ) := (f s + f (s + u)) / 2
  let a (u : ℝ) := V k (t i + s) (t i + (s + u))
  have hc : Continuous (fun u => f (s + u)) := hf.comp (continuous_const.add continuous_id)
  have hg : Integrable g D.law.toMeasure :=
    D.integrable ((continuous_const.add hc).div_const _)
  have herr : ∀ᵐ u ∂D.law.toMeasure, ‖a u - g u‖ ≤ ε := by
    filter_upwards [D.support] with u hu
    rw [Real.norm_eq_abs]
    have hs' : |s| ≤ T + D.length := by
      rw [abs_of_nonneg hs.1]
      exact hs.2.trans (le_add_of_nonneg_right D.nonneg)
    exact (hi s (s + u) hs' (by
        rw [abs_of_nonneg (add_nonneg hs.1 hu.1)]
        exact add_le_add hs.2 hu.2)).le
  have hm : Measurable a := (hv k).comp
    (show Measurable (fun u => (t i + s, t i + (s + u))) by fun_prop)
  have hi' : Integrable (fun u => a u - g u) D.law.toMeasure :=
    Integrable.of_bound (hm.aestronglyMeasurable.sub hg.aestronglyMeasurable) ε herr
  have ha : Integrable a D.law.toMeasure := by
    simpa only [Pi.add_def, sub_add_cancel] using hi'.add hg
  have heq : (∫ u, g u ∂D.law.toMeasure) = (f s + D.average f s) / 2 := by
    rw [show g = fun u => (f s + f (s + u)) / 2 from rfl, integral_div,
      integral_add (integrable_const _) (D.integrable hc)]
    simp [average]
  rw [← heq, front, ← integral_sub ha hg]
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const herr

end Delay

namespace Shoulder

/-- Signed correction after dividing the loop by two. -/
def radial (A : Shoulder) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  let b := fun t => ∫ u in (0 : ℝ)..t, v u
  ((A.delayAt 2 ⟨zero_le_two, le_rfl⟩).average b s - b s) / 2 -
    A.delay.coefficient * v s

theorem signal (A : Shoulder) (h : Trace f v C) (s : ℝ) :
    A.delay.signal f v s =
      (f s + (A.delayAt 0 ⟨le_rfl, zero_le_two⟩).average f s) / 2 + A.radial v s := by
  let b := fun t => ∫ u in (0 : ℝ)..t, v u
  let R := A.delayAt 2 ⟨zero_le_two, le_rfl⟩
  have hb : Continuous b := intervalIntegral.continuous_primitive h.integrable 0
  have hr : R.average f s = R.average b s + f 0 := by
    have he (x : ℝ) : f x = b x + f 0 := (h.primitive x).trans (add_comm _ _)
    exact (congrArg (fun g => R.average g s) (funext he)).trans (R.average_add_const hb _ _)
  rw [Delay.signal, delay, Delay.mix_average _ _ h.continuous]
  change (_ + R.average f s) / 2 - A.delay.coefficient * v s =
    _ + ((R.average b s - b s) / 2 - A.delay.coefficient * v s)
  rw [hr, show f s = f 0 + b s from h.primitive s]
  ring

end Shoulder

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
