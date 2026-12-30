module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Stop

/-! Admissible local moves of the exploration.
The two posterior kernels keep the two marginals separately.
A full disclosure only needs to continue on actual samples. -/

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

abbrev Live (T Ω : Type) [MeasurableSpace Ω] :=
  State T → Measure Ω → Measure Ω → Prop

inductive Move (live : Live T Ω) (fail : State T → Prop)
    (J : T → Ω → ℝ) (a : Ω → A) (θ : ℝ) (s : State T) (μ ν : Measure Ω) : Prop
  | ended (h : Compare μ ν a 0)
  | stopped (h : fail s) (hv : Seen s J μ ν)
  | single (i : T) (P Q : Kernel Ω Ω) [IsMarkovKernel P] [IsMarkovKernel Q]
      (hi : s i = .fresh) (hr : Reveal μ ν P Q) (hq : Quiet μ ν θ Q)
      (equal : ∀ x, live (update s i .agree) (P x) (Q x))
      (other : ∀ x y, live (update s i .first) (P x) (Q y))
  | bulk (i : T) (P Q : Kernel Ω Ω) [IsMarkovKernel P] [IsMarkovKernel Q]
      (hi : s i = .fresh) (hr : Reveal μ ν P Q)
      (hp : θ/2 ≤ (∫ x, J i x ∂μ) + ∫ y, J i y ∂ν)
      (seen : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν,
        live (update s i (if J i x = 0 ∧ J i y = 0 then .second else .hit)) (P x) (Q y))

/-- A family of states supporting the updates. It can be larger
than the set reached from any particular starting pair. -/
def Runs (fail : State T → Prop) (J : T → Ω → ℝ) (a : Ω → A) (θ : ℝ)
    (μ ν : Measure Ω) : Prop :=
  ∃ live : Live T Ω, live (start T) μ ν ∧
    ∀ s, ∀ (u v : Measure Ω), IsProbabilityMeasure u → IsProbabilityMeasure v →
      live s u v → Move live fail J a θ s u v

theorem adjusted (hf : Bounded f) (hg : Bounded g) :
    Test (fun x => f x - g x) 2 ∧ Test (fun x => f x + g x) 2 := by
  have he : ∀ x, |f x| + |g x| ≤ 2 := by
    intro x
    rw [abs_of_nonneg (hf.lower x),abs_of_nonneg (hg.lower x)]
    exact (add_le_add (hf.upper x) (hg.upper x)).trans_eq one_add_one_eq_two
  exact ⟨⟨hf.measurable.sub hg.measurable,fun x => (abs_sub _ _).trans (he x)⟩,
    ⟨hf.measurable.add hg.measurable,fun x => (abs_add_le _ _).trans (he x)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
