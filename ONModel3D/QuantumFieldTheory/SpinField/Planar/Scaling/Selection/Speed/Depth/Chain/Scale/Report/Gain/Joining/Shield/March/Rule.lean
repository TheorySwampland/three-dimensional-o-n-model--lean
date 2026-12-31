module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Predict

/-! Local disclosure with two ways of conditioning, depending on
the sum of the two posterior hit probabilities. A bulk step keeps
its observed hit on every subsequent branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March

open Function MeasureTheory ProbabilityTheory
open Frontier (Bounded Reads Compare)
open Sweep (State Status Seen Quiet Move Live Reveal)
open scoped Classical ProbabilityTheory

variable {T Ω A U : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {i : T} {s : State T} {J : T → Ω → ℝ} {θ : ℝ} {a : Ω → A}
    {live : Live T Ω} {fail : State T → Prop}

structure Single (live : Live T Ω) (s : State T) (i : T) (μ ν : Measure Ω)
    (a : Ω → U) (P Q : Kernel Ω Ω) : Prop where
  reveal : Reveal μ ν P Q
  same : ∀ x y, a x = a y → Q x = Q y
  equal : ∀ x, live (update s i .agree) (P x) (Q x)
  other : ∀ x y, live (update s i .first) (P x) (Q y)

def SingleStep (live : Live T Ω) (s : State T) (i : T) (μ ν : Measure Ω)
    (J : T → Ω → ℝ) (θ : ℝ) : Prop :=
  ∃ (U : Type) (u : Ω → U) (ξ : Measure Ω), IsProbabilityMeasure ξ ∧
    Predicts μ ξ u (J i) θ ∧ Predicts ν ξ u (J i) θ ∧
    ∃ P Q : Kernel Ω Ω, IsMarkovKernel P ∧ IsMarkovKernel Q ∧ Single live s i μ ν u P Q

def label (j : Ω → ℝ) (x y : Ω) : Status :=
  if j x = 0 ∧ j y = 0 then .second else .hit

omit [MeasurableSpace Ω] in
theorem label_ne (j : Ω → ℝ) (x y : Ω) : label j x y ≠ .fresh := by
  unfold label
  split <;> decide

def BulkStep (live : Live T Ω) (s : State T) (i : T) (μ ν : Measure Ω)
    (J : T → Ω → ℝ) : Prop :=
  ∃ P Q : Kernel Ω Ω, IsMarkovKernel P ∧ IsMarkovKernel Q ∧
    Reveal μ ν P Q ∧ ∀ᵐ x ∂μ, ∀ᵐ y ∂ν,
      live (update s i (label (J i) x y)) (P x) (Q y)

structure Inspect (live : Live T Ω) (s : State T) (i : T) (μ ν : Measure Ω)
    (J : T → Ω → ℝ) (θ : ℝ) : Prop where
  one : SingleStep live s i μ ν J θ
  all : BulkStep live s i μ ν J

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem Inspect.move (hp : Inspect live s i μ ν J θ) (hi : s i = .fresh)
    {run : Live T Ω}
    (he : ∀ v, v ≠ .fresh → ∀ u w, live (update s i v) u w → run (update s i v) u w) :
    Move run fail J a θ s μ ν := by
  rcases le_total ((∫ x, J i x ∂μ) + ∫ y, J i y ∂ν) (θ/2) with h|h
  · obtain ⟨U,u,ξ,hξ,h₁,h₂,P,Q,hP,hQ,h₀⟩ := hp.one
    exact .single i P Q hi h₀.reveal (quiet (comparison h₁ h₂ h) h₀.same)
      (fun x => he _ (by decide) _ _ (h₀.equal x))
      (fun x y => he _ (by decide) _ _ (h₀.other x y))
  obtain ⟨P,Q,hP,hQ,h₀,h₁⟩ := hp.all
  refine .bulk i P Q hi h₀ h ?_
  filter_upwards [h₁] with x hx
  filter_upwards [hx] with y hy
  exact he _ (label_ne _ _ _) _ _ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March
end
