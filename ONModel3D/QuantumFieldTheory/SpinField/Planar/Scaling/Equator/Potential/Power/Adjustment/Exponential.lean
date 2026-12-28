module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Transfer the uniform exponential one-arm estimate to translates
of each fixed bounded time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

/-- Local integrals with a common bound for all centers. -/
def WindowCost (E : ℝ → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
    IntegrableOn E (Icc (t - L) (t + L)) ∧ (∫ s in Icc (t - L) (t + L), E s) ≤ C

theorem WindowCost.of_exponential {E : ℝ → ℝ} {α D : ℝ} (ha : 0 ≤ α) (hd : 0 ≤ D)
    (hm : Measurable E) (hn : ∀ s, 0 ≤ E s)
    (h : ∀ t : ℝ, Integrable (fun s => Real.exp (-α * |s-t|) * E s) ∧
      (∫ s, Real.exp (-α * |s-t|) * E s) ≤ D) : WindowCost E := by
  intro L _
  let C := Real.exp (α * L)
  have hc : 0 ≤ C := (Real.exp_pos _).le
  refine ⟨C * D, mul_nonneg hc hd, fun t => ?_⟩
  let I := Icc (t-L) (t+L)
  let g (s : ℝ) := Real.exp (-α * |s-t|) * E s
  have hi : Integrable (fun s => C * g s) := (h t).1.const_mul C
  have hg : ∀ s, 0 ≤ C * g s := fun s => mul_nonneg hc
    (mul_nonneg (Real.exp_pos _).le (hn s))
  have he : ∀ᵐ s ∂volume.restrict I, E s ≤ C * g s := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with s hs
    have hl : |s-t| ≤ L := abs_le.mpr
      ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    unfold C g
    rw [← mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_left (hn _) (Real.one_le_exp_iff.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hl ha]))
  have hi' : IntegrableOn E I :=
    hi.restrict.mono' hm.aestronglyMeasurable
      (he.mono fun s hs => by rwa [Real.norm_of_nonneg (hn s)])
  refine ⟨hi', (integral_mono_ae hi' hi.restrict he).trans
    ((setIntegral_le_integral hi (.of_forall hg)).trans ?_)⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h t).2 hc

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
