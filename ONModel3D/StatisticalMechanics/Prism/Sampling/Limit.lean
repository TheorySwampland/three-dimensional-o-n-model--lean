module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Samples
import ONModel3D.StatisticalMechanics.Prism.Sampling.Weak
import ONModel3D.StatisticalMechanics.Prism.Sampling.Translate
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A common subsequence for the smoothed transforms and their translates,
ising-ii/prism/sampling.md, lines 32–37. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory Complex
open scoped Topology ContDiff

def AxisLimit (f : ℕ → ℂ → ℂ) (G : (ℝ → ℂ) → ℂ) : Prop :=
  ∀ {h : ℝ → ℂ}, ContDiff ℝ ∞ h → HasCompactSupport h →
    Tendsto (fun n => smooth (f n) h 0) atTop (𝓝 (G h))

variable {r : ℕ → ℕ} {B : ℕ → ℝ} {C : ℝ} {f : ℕ → ℂ → ℂ} {a : ℕ → ℂ}
  {G : (ℝ → ℂ) → ℂ} {h : ℝ → ℂ}

theorem Samples.exists_axisLimit (p : Samples r B C f a) :
    ∃ (φ : ℕ → ℕ) (G : (ℝ → ℂ) → ℂ), StrictMono φ ∧ AxisLimit (f ∘ φ) G := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 p.axis
  let u (n : ℕ) (y : ℝ) := f (N + n) (y * I)
  obtain ⟨k, hk, hu⟩ := exists_subseq_integrals (u := u) (C := C)
    (fun n => (hN _ (Nat.le_add_right N n)).1) (fun n => (hN _ (Nat.le_add_right N n)).2)
  let φ (n : ℕ) := N + k n
  refine ⟨φ, fun h => limUnder atTop (fun n => smooth (f (φ n)) h 0),
    fun _ _ hij => Nat.add_lt_add_left (hk hij) N, ?_⟩
  intro h hc hs
  apply tendsto_nhds_limUnder
  obtain ⟨c, ht⟩ := hu _ (integrable_axis hc hs)
  refine ⟨c / (2 * (Real.pi : ℂ)), ?_⟩
  simpa only [smooth_apply, ofReal_zero, zero_mul, neg_zero, exp_zero, one_mul,
    Function.comp_apply, φ, u] using ht.div_const (2 * (Real.pi : ℂ))

theorem AxisLimit.shift (hl : AxisLimit f G) (hc : ContDiff ℝ ∞ h)
    (hs : HasCompactSupport h) (t : ℝ) :
    Tendsto (fun n => smooth (f n) h t) atTop (𝓝 (G (fun x => h (x + t)))) := by
  have ht : ContDiff ℝ ∞ (fun x => h (x + t)) := hc.comp (contDiff_id.add contDiff_const)
  have hk : HasCompactSupport (fun x => h (x + t)) := hs.comp_homeomorph (Homeomorph.addRight t)
  exact (hl ht hk).congr' (Eventually.of_forall fun n => (smooth_shift (f n) h t).symm)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
