module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Replace an initial mark by its fixed-report expectation.
Include the deterministic crossing cost in this first report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark

open Finset MeasureTheory ProbabilityTheory
open Shield Shield.Frontier
open scoped Classical ProbabilityTheory
variable {T Ω : Type} [MeasurableSpace Ω] {L : Frontier.Layout T}
    {e : T} {μ ν : Measure Ω} {X : Survey T Ω} {q θ δ ε B : ℝ}
    {K P R : Kernel Ω Ω} [IsMarkovKernel K] [IsMarkovKernel P] [IsMarkovKernel R]
    {f g : Ω → ℝ} {ex : Exterior Ω}

def value (P : Kernel Ω Ω) (f : Ω → ℝ) (δ : ℝ) (x : Ω) :=
  ((∫ y, f y ∂P x) + δ)/2

theorem bounded (hf : Bounded f) (hδ : 0 ≤ δ) (hu : δ ≤ 1) :
    Bounded (value P f δ) := by
  have h := hf.average P
  refine ⟨(h.measurable.add measurable_const).div_const 2,fun x => ?_,fun x => ?_⟩
  · exact div_nonneg (add_nonneg (h.lower x) hδ) zero_le_two
  unfold value
  linarith only [h.upper x,hu]

theorem small [IsProbabilityMeasure ν] (hf : Bounded f) (hs : P ∘ₘ ν = ν)
    (hδ : δ ≤ ε) (hm : (∫ x, f x ∂ν) ≤ ε) : (∫ x, value P f δ x ∂ν) ≤ ε := by
  unfold value
  rw [integral_div,integral_add ((hf.average P).integrable _) (integrable_const _),
    hf.invariant P hs,integral_const,probReal_univ,one_smul]
  linarith

theorem prediction_le (h : ∀ x, Cross (R x) (P x) f δ (X.choices e) X.hit)
    (hf : Bounded f) (hj : ∀ i, Bounded (X.hit i)) (ht : R ∘ₖ K = K)
    (h₁ : X.first e = value P f δ)
    (h₂ : ∀ x, X.second e x = ∫ y, alarm (X.choices e) X.hit y ∂P x)
    (ha : Bounded (X.first e)) (hb : Bounded (X.second e)) (hB : 2 ≤ B) (x : Ω) :
    (∫ y, f y ∂K x) ≤ B * prediction X e K x := by
  let A := alarm (X.choices e) X.hit
  have hA : Bounded A := bounded_alarm hj _
  have i₁ := ha.integrable (K x)
  have i₂ := hb.integrable (K x)
  have ir := (hA.average R).integrable (K x)
  have hi : Integrable (fun y => X.first e y + X.second e y) (K x) := i₁.add i₂
  have hu : Integrable (fun y => X.first e y + X.second e y + ∫ z, A z ∂R y) (K x) :=
    hi.add ir
  have he : (∫ y, ∫ z, f z ∂R y ∂K x) ≤ ∫ y, B * (X.first e y + X.second e y +
      ∫ z, A z ∂R y) ∂K x := by
    refine integral_mono ((hf.average R).integrable _) (hu.const_mul B) fun y => ?_
    have hh := h y f hf (fun _ _ he => he)
    have hn := add_nonneg (add_nonneg (ha.lower y) (hb.lower y)) ((hA.average R).lower y)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hB hn)
    rw [h₁,h₂]
    unfold value A
    have h₃ := (hA.average R).lower y
    have h₄ := (hA.average P).lower y
    unfold A at h₃ h₄
    linarith only [hh,h₃,h₄]
  rw [hf.iterate K R,ht,integral_const_mul,integral_add hi ir,hA.iterate K R,ht] at he
  unfold prediction inside
  rw [integral_add hi (hA.integrable _)]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark
end
