module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Census

/-! Delete just the part of the first test that lies on its own alarm. The second alarm still pays its entire mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep

open Finset Function MeasureTheory ProbabilityTheory
open Stress.Fixed.Gap.Report (Test)
open Frontier (Bounded Reads Compare Cross alarm bounded_alarm triggered mem_triggered)
open scoped Classical ProbabilityTheory

variable {T Ω A : Type} [MeasurableSpace Ω] {s : State T} {i : T}
    {θ δ : ℝ} {W : State T → ℝ} {μ ν : Measure Ω} {f g : Ω → ℝ}
    {P Q : Kernel Ω Ω} {J : T → Ω → ℝ} {a : Ω → A} {F : Finset (Finset T)}

def kept (f g : Ω → ℝ) (x : Ω) := f x * (1-g x)

theorem kept_le (hf : Bounded f) (hg : Bounded g) (x : Ω) :
    kept f g x ≤ f x :=
  mul_le_of_le_one_right (hf.lower _) (sub_le_self _ (hg.lower x))

theorem kept_bounded (hf : Bounded f) (hg : Bounded g) :
    Bounded (kept f g) :=
  ⟨hf.measurable.mul (measurable_const.sub hg.measurable),
    fun x => mul_nonneg (hf.lower x) (sub_nonneg.mpr (hg.upper x)),
    fun x => (kept_le hf hg x).trans (hf.upper x)⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem kept_compare (hf : Bounded f) (hg : Bounded g) (ha : Reads a f)
    (he : Compare μ ν a 0) :
    gap μ ν (kept f g) (fun y => f y + g y) ≤ 0 := by
  rw [gap,sub_nonpos,integral_add (hf.integrable ν) (hg.integrable ν)]
  refine (integral_mono ((kept_bounded hf hg).integrable μ) (hf.integrable μ)
    (kept_le hf hg)).trans ?_
  exact (he _ hf ha).trans (add_le_add le_rfl (integral_nonneg hg.lower))

theorem kept_loss (hf : Bounded f) (hg : Bounded g) :
    gap μ ν (kept f g) (fun y => f y + g y) ≤
      1 - (∫ x, g x ∂μ) - ∫ y, g y ∂ν := by
  have he : (∫ x, kept f g x ∂μ) ≤ 1 - ∫ x, g x ∂μ := by
    have hi : Integrable (fun x => (1:ℝ) - g x) μ :=
      (integrable_const _).sub (hg.integrable _)
    have hj := integral_mono ((kept_bounded hf hg).integrable μ) hi fun x =>
      mul_le_of_le_one_left (sub_nonneg.mpr (hg.upper x)) (hf.upper x)
    simpa only [integral_sub (integrable_const _) (hg.integrable μ),
      integral_const,probReal_univ,one_smul] using hj
  rw [gap,integral_add (hf.integrable ν) (hg.integrable ν)]
  exact sub_le_sub he (le_add_of_nonneg_left (integral_nonneg hf.lower))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
