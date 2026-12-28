module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field

/-! Moment control of finite polynomials in magnetic windows and velocities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}

/-- All absolute moments are taken under the same prior. -/
structure Window (ν : ProbabilityMeasure Ω) (F : Ω → ℝ) : Prop where
  measurable : Measurable F
  moment : ∀ d : ℕ, Integrable (fun ω => |F ω| ^ d) ν.toMeasure

variable {F G : Ω → ℝ}

theorem Controlled.window {c B : ℝ} (h : Controlled ν c B F) (hc : 0 < c) (hB : 1 ≤ B) :
    Window ν F := ⟨h.measurable, fun d => (h.abs_moment hc hB d).1⟩

namespace Window

theorem integrable (hf : Window ν F) : Integrable F ν.toMeasure := by
  refine (hf.moment 1).mono' hf.measurable.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, pow_one]

theorem const (ν : ProbabilityMeasure Ω) (a : ℝ) : Window ν (fun _ => a) :=
  ⟨measurable_const, fun _ => integrable_const _⟩

theorem abs (hf : Window ν F) : Window ν (fun ω => |F ω|) :=
  ⟨continuous_abs.measurable.comp hf.measurable,
    fun d => by simpa only [abs_abs] using hf.moment d⟩

theorem add (hf : Window ν F) (hg : Window ν G) : Window ν (fun ω => F ω + G ω) := by
  have hm := hf.measurable.add hg.measurable
  refine ⟨hm, fun d =>
    (((hf.moment d).add (hg.moment d)).const_mul ((2 : ℝ) ^ (d - 1))).mono_nonneg
      ((continuous_abs.measurable.comp hm).pow_const d).aestronglyMeasurable
      (.of_forall fun _ => by positivity) (.of_forall fun ω => ?_)⟩
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (F ω) (G ω)) d).trans
    (add_pow_le (abs_nonneg _) (abs_nonneg _) d)

theorem mul (hf : Window ν F) (hg : Window ν G) : Window ν (fun ω => F ω * G ω) := by
  have hm := hf.measurable.mul hg.measurable
  refine ⟨hm, fun d => ((hf.moment (d * 2)).add (hg.moment (d * 2))).mono_nonneg
    ((continuous_abs.measurable.comp hm).pow_const d).aestronglyMeasurable
    (.of_forall fun _ => by positivity) (.of_forall fun ω => ?_)⟩
  rw [Pi.add_apply, abs_mul, mul_pow, pow_mul, pow_mul]
  nlinarith [sq_nonneg (|F ω| ^ d - |G ω| ^ d)]

theorem bound (hf : Window ν F) (hm : Measurable G)
    (h : ∀ ω, |G ω| ≤ F ω) : Window ν G := by
  refine ⟨hm, fun d => (hf.moment d).mono_nonneg
    ((continuous_abs.measurable.comp hm).pow_const d).aestronglyMeasurable
    (.of_forall fun _ => by positivity) (.of_forall fun ω => ?_)⟩
  exact pow_le_pow_left₀ (abs_nonneg _) ((h ω).trans (le_abs_self _)) _

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
