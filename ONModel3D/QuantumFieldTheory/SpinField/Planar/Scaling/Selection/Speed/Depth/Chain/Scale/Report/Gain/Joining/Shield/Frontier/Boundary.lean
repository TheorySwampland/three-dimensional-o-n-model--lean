module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Alarm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Survey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A raw boundary separates the unobserved inside
from any exterior test. A conditional estimate can therefore be
used with all observations in the other boxes left in place. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

variable {T Ω : Type} [MeasurableSpace Ω] {L : Layout T}
    {I O S : Finset T} {e : T} {b : ℕ} {μ ν : Measure Ω}
    {J g : T → Ω → ℝ} {f : Ω → ℝ} {q C ε B : ℝ}
    {X : Survey T Ω} {V : ℕ}

structure Exterior (Ω : Type) where
  info : MeasurableSpace Ω

variable {θ : ℝ} {outside : Exterior Ω} {K : Ω → Measure Ω}

def inside (X : Survey T Ω) (e : T) (x : Ω) : ℝ :=
  X.first e x + X.second e x + alarm (X.choices e) X.hit x

def prediction (X : Survey T Ω) (e : T) (K : Ω → Measure Ω) (x : Ω) : ℝ :=
  ∫ y, inside X e y ∂K x

/-- The local conditional kernel keeps the current history and
the raw boundary. Only its integration against exterior factors
is used after the local test. -/
structure Boundary (X : Survey T Ω) (L : Layout T) (μ : Measure Ω)
    (e : T) (outside : Exterior Ω) (K : Ω → Measure Ω) : Prop where
  raw : ∀ i, L.apart e i → Measurable[outside.info] (X.hit i)
  report : ∀ i, L.apart e i → ∀ f, X.report i f → Measurable[outside.info] f
  factor : ∀ f : Ω → ℝ, Bounded f → Measurable[outside.info] f →
    Integrable (fun x => prediction X e K x * f x) μ ∧
      (∫ x, prediction X e K x * f x ∂μ) = ∫ x, inside X e x * f x ∂μ

def Detected (X : Survey T Ω) (e : T) (θ : ℝ) (K : Ω → Measure Ω) : Prop :=
  ∀ x, X.hit e x ≠ 0 → θ/4 ≤ θ/8 + prediction X e K x

theorem Detected.pointwise (h : Detected X e θ K) (hθ : 0 < θ)
    (hj : ∀ i, Bounded (X.hit i)) (hf : Bounded (X.first e)) (hg : Bounded (X.second e))
    (x : Ω) : X.hit e x ≤ 8/θ * prediction X e K x := by
  by_cases h₀ : X.hit e x = 0
  · rw [h₀]
    exact mul_nonneg (by positivity) (integral_nonneg fun y =>
      add_nonneg (add_nonneg (hf.lower y) (hg.lower y))
        ((bounded_alarm hj (X.choices e)).lower y))
  refine ((hj e).upper x).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hθ]
  linarith only [h x h₀]

variable [IsFiniteMeasure μ]

theorem Boundary.charge (h : Boundary X L μ e outside K)
    (hd : Detected X e θ K) (hθ : 0 < θ)
    (hj : ∀ i, Bounded (X.hit i)) (hf : Bounded (X.first e)) (hg : Bounded (X.second e))
    (hw : Bounded f) (hm : Measurable[outside.info] f) :
    (∫ x, X.hit e x * f x ∂μ) ≤ 8/θ * ((∫ x, X.first e x * f x ∂μ) +
      (∫ x, X.second e x * f x ∂μ) +
      ∑ S ∈ X.choices e, ∫ x, reading S X.hit x * f x ∂μ) := by
  obtain ⟨hi,hp⟩ := h.factor f hw hm
  have h₁ := (hf.mul hw).integrable μ
  have h₂ := (hg.mul hw).integrable μ
  have h₁₂ : Integrable (fun x => X.first e x * f x + X.second e x * f x) μ := h₁.add h₂
  have h₃ := ((bounded_alarm hj (X.choices e)).mul hw).integrable μ
  calc
    _ ≤ ∫ x, 8/θ * (prediction X e K x * f x) ∂μ :=
      integral_mono (((hj _).mul hw).integrable μ) (hi.const_mul _) fun x => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hd.pointwise hθ hj hf hg x) (hw.lower x)
    _ ≤ _ := by
      rw [integral_const_mul,hp]
      simp only [inside,add_mul]
      rw [integral_add h₁₂ h₃,integral_add h₁ h₂]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (alarm_mul hj _ hw)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
