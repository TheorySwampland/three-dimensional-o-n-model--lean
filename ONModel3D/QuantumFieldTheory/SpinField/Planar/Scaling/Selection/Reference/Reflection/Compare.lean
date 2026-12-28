module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Limit
import Mathlib.Tactic.Linarith

/-! A small uniform change in the response leaves the limiting source
unchanged. The zero-source tilt is held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

namespace Tilt

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω]
    [OpensMeasurableSpace Ω] {T S : Tilt Ω} {d : ℝ} {f : SpinTest 2}

/-- A deterministic additive perturbation changes the exponential
moment by at most its own exponential factor. -/
theorem exp_compare (he : S.sample = T.sample)
    (hd : ∀ x, S.observable x f - T.observable x f ≤ d) :
    (∫ ω, exp (ω f) ∂S.law.toMeasure) ≤ exp d * (∫ ω, exp (ω f) ∂T.law.toMeasure) := by
  have hc : Continuous (fun ω : Field 2 => exp (ω f)) := (continuous_eval_const f).rexp
  have hi (V : Tilt Ω) : Integrable (fun x => exp (V.observable x f)) T.sample.toMeasure :=
    (hc.comp V.continuous_observable).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [law, law, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, he,
    integral_map S.continuous_observable.measurable.aemeasurable hc.aestronglyMeasurable,
    integral_map T.continuous_observable.measurable.aemeasurable hc.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_mono (hi _) ((hi _).const_mul _) fun x => ?_
  rw [← exp_add, exp_le_exp]
  exact sub_le_iff_le_add.mp (hd x)

theorem exp_sandwich (he : S.sample = T.sample)
    (hd : ∀ x, |S.observable x f - T.observable x f| ≤ d) :
    exp (-d) * (∫ ω, exp (ω f) ∂T.law.toMeasure) ≤ (∫ ω, exp (ω f) ∂S.law.toMeasure) ∧
    (∫ ω, exp (ω f) ∂S.law.toMeasure) ≤ exp d * (∫ ω, exp (ω f) ∂T.law.toMeasure) := by
  refine ⟨?_, exp_compare he (fun x => (abs_le.mp (hd x)).2)⟩
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact exp_compare he.symm (fun x => by linarith only [(abs_le.mp (hd x)).1])

end Tilt

namespace Reflection

variable {Ω : ℕ → Type*} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)]
    {T S : ∀ n, Tilt (Ω n)} {p : Seminorm ℝ (SpinTest 2)}
    {M : SpinTest 2 → ℝ} {G : Source} {μ : FieldLaw 2} {d : ℕ → ℝ}

/-- Version of the local experiment on the same underlying probability. -/
def Close (T S : ∀ n, Tilt (Ω n)) (p : Seminorm ℝ (SpinTest 2)) (d : ℕ → ℝ) : Prop :=
  Tendsto d atTop (𝓝 0) ∧ ∀ᶠ n in atTop, (S n).sample = (T n).sample ∧
    ∀ f, p f ≤ 1 → ∀ x, |(S n).observable x f - (T n).observable x f| ≤ d n

theorem Close.approaches (h : Close T S p d) (ht : Approaches (fun n => (T n).law) G) :
    Approaches (fun n => (S n).law) G := by
  intro f
  have hs : ∀ᶠ t : ℝ in 𝓝 0, p (t • f) ≤ 1 := by
    have hc : Tendsto (fun t : ℝ => ‖t‖ * p f) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => ‖t‖ * p f) by fun_prop).tendsto 0
    simpa only [map_smul_eq_mul] using hc.eventually_le_const zero_lt_one
  filter_upwards [ht f, hs] with t hl hu
  have he := h.2.mono fun n hn => Tilt.exp_sandwich hn.1 (hn.2 _ hu)
  simp only [map_smul, smul_eq_mul] at he
  have h₀ := h.1.neg.rexp.mul hl
  have h₁ := h.1.rexp.mul hl
  rw [neg_zero, exp_zero, one_mul] at h₀
  rw [exp_zero, one_mul] at h₁
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ h₁
    (he.mono fun _ hn => hn.1) (he.mono fun _ hn => hn.2)

theorem Close.tendsto (h : Close T S p d) (L : Tilt.Calibration T p M)
    (hg : Generates (line M) μ) : Tendsto (fun n => (S n).law) atTop (𝓝 μ) := by
  have hb := L.small.bounded (mul_nonneg L.nonneg (exp_pos _).le) L.ratio_bound
  refine (h.approaches (L.small.approaches L.ratio_limit)).tendsto (B := exp 1 * (L.C * exp 1 *
    exp (1/2))) L.continuous ?_ hg
  filter_upwards [h.2, hb, h.1.eventually_le_const zero_lt_one] with n hn hb' hd
  intro f hf
  refine ⟨(S n).integrable_exp f, ((Tilt.exp_sandwich hn.1 (hn.2 f hf)).2).trans ?_⟩
  rw [mul_comm (L.C * exp 1) (exp (1/2))]
  exact mul_le_mul (exp_le_exp.mpr hd) (hb' f hf).2
    (integral_nonneg fun _ => (exp_pos _).le) (exp_pos _).le

end Reflection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
