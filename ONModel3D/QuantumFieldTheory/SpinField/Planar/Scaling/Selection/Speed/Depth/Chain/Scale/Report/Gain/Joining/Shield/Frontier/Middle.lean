module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Boundary
import Mathlib.Tactic.Linarith

/-! Use the fixed-depth middle band first. Discard its
extra report by averaging under the sample with the raw boundary.
The posterior probability of the alarm remains a report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

variable {T Ω : Type} [MeasurableSpace Ω] {L : Layout T}
    {I O S : Finset T} {e : T} {b : ℕ} {μ ν : Measure Ω}
    {J g : T → Ω → ℝ} {f : Ω → ℝ} {q C ε B : ℝ}
    {X : Survey T Ω} {V : ℕ}

open ProbabilityTheory
open scoped ProbabilityTheory

variable {A : Type} {a : Ω → A} {δ θ : ℝ}
    {K P R Q : Kernel Ω Ω}

/-- The four kernels condition respectively on local and boundary
values, local and middle values, all three, and local values alone. -/
structure Middle (X : Survey T Ω) (μ : Measure Ω) (e : T) (a : Ω → A)
    (θ : ℝ) (K P R Q : Kernel Ω Ω) : Prop where
  tower : R ∘ₖ K = K
  center : Q ∘ₖ K = Q
  stationary : P ∘ₘ μ = μ
  second : ∀ x, X.second e x = ∫ y, alarm (X.choices e) X.hit y ∂P x
  first : ∀ x, Compare (P x) (Q x) a (X.first e x)
  marked : ∀ x, X.hit e x ≠ 0 → ∃ f, Bounded f ∧ Reads a f ∧
    θ/4 ≤ (∫ y, f y ∂K x) - ∫ y, f y ∂Q x

variable [IsMarkovKernel K] [IsMarkovKernel P] [IsMarkovKernel R] [IsMarkovKernel Q]

omit [IsMarkovKernel K] [IsMarkovKernel R] [IsMarkovKernel Q] in
theorem Middle.mean [IsProbabilityMeasure μ] (h : Middle X μ e a θ K P R Q)
    (hj : ∀ i, Bounded (X.hit i)) :
    (∫ x, X.second e x ∂μ) = ∫ x, alarm (X.choices e) X.hit x ∂μ := by
  simp_rw [h.second]
  exact (bounded_alarm hj _).invariant P h.stationary

omit [IsMarkovKernel P] in
theorem Middle.detect (h : Middle X μ e a θ K P R Q)
    (hj : ∀ i, Bounded (X.hit i)) (hf : Bounded (X.first e)) (hg : Bounded (X.second e))
    (hδ : δ ≤ θ/8) (hc : ∀ x, Cross (R x) (P x) a δ (X.choices e) X.hit) :
    Detected X e θ K := by
  intro x hx
  obtain ⟨f,hf',ha,he⟩ := h.marked x hx
  let E := alarm (X.choices e) X.hit
  have hb : Bounded E := bounded_alarm hj _
  have hq := (hf'.average Q).integrable (K x)
  have h₀ : Integrable (fun _ => δ) (K x) := integrable_const _
  have h₁ := hf.integrable (K x)
  have h₂ := hg.integrable (K x)
  have h₃ := hb.integrable (K x)
  have h₄ := (hb.average R).integrable (K x)
  have h₁₂ : Integrable (fun y => X.first e y + X.second e y) (K x) := h₁.add h₂
  have hq₀ : Integrable (fun y => (∫ z, f z ∂Q y) + δ) (K x) := hq.add h₀
  have h₁₂₄ : Integrable (fun y => X.first e y + X.second e y + ∫ z, E z ∂R y) (K x) :=
    h₁₂.add h₄
  have ht : (∫ y, ∫ z, f z ∂R y ∂K x) ≤
      ∫ y, ((∫ z, f z ∂Q y) + δ) +
        (X.first e y + X.second e y + ∫ z, E z ∂R y) ∂K x := by
    refine integral_mono ((hf'.average R).integrable _) (hq₀.add h₁₂₄) fun y => ?_
    have hi := h.first y f hf' ha
    have hp := hc y f hf' ha
    rw [h.second y]
    unfold E
    linarith only [hi,hp]
  rw [integral_add hq₀ h₁₂₄,integral_add hq h₀,
    integral_add h₁₂ h₄, hf'.iterate K R, hf'.iterate K Q, hb.iterate K R,
    h.tower,h.center,integral_const,probReal_univ,one_smul] at ht
  change θ/4 ≤ θ/8 + ∫ y, X.first e y + X.second e y + E y ∂K x
  rw [integral_add h₁₂ h₃]
  linarith only [he,ht,hδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
