module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Price.Variation

/-! The same estimate applies both to separate integral and growth tests and to a single common representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary.Measured

open Finset MeasureTheory Filter Network Network.Flow
open UniqueCFT.Report (Law)
open Real (exp)
open Initial (Truncation Margin cap)
open Activation (Record)
open Activation.Record (Reading Test ceiling vacuum charge series)
open scoped Classical Topology

variable {B r y t b C χ γ x z v u : ℝ} {Ω I Z : Type} [MeasurableSpace Ω]
    [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {n d : ℕ} {g : (I → Z) → ℝ}

theorem Evaluated.cost (h : Evaluated μ Q g x (q.mean g) b χ B r y d n)
    (hr : Margin d C B γ y r) (hu : 0 ≤ u) (hn : (n:ℝ)+1 ≤ C*u)
    (hc : exp r ≤ 3/2) (hq : Base μ Q q b) (hg : ∀ i, g i ∈ Set.Icc 0 1) :
    |x-q.mean g| ≤ γ * exp u * (q.mean g)^χ := by
  obtain ⟨κ,W,hW,F,η,θ,A,C₁,t,X,D,T,w,rfl,rfl,ht,hw,he,hx,hp,hf⟩ := h
  have hv := q.mean_nonneg fun i => (hg i).1
  refine hf.cost hr hu hn hv ?_
  rcases ht with ht|ht
  · exact ht.change hq hg hx hc hp hw he
  exact (ht.change hq hg hw he hx ((Real.exp_le_exp.mpr hp).trans hc)
    (ht.hasSum hq hg _ (Activation.Record.vacuum_mem hw) hc hp)).trans
      (mul_le_mul_of_nonneg_right (Activation.Record.error_le
        (Activation.Record.charge_nonneg D hq.positive) hp) (Real.rpow_nonneg hv _))

theorem fraction (h : |x-v| ≤ γ * exp u * v^χ)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hg : 0 ≤ γ) (hc : 0 ≤ χ) (hc' : χ ≤ 1) :
    v ≤ x + γ * exp u ∧ x ≤ (1+γ*exp u) * v^χ := by
  have h₁ := Real.rpow_le_one hv.1 hv.2 hc
  have h₂ : v ≤ v^χ := by
    have hh := Real.rpow_le_rpow_of_exponent_ge' hv.1 hv.2 hc hc'
    rwa [Real.rpow_one] at hh
  constructor
  · have h₃ := (abs_le.mp h).1
    have h₄ := mul_le_of_le_one_right (mul_nonneg hg (Real.exp_pos u).le) h₁
    linarith only [h₃,h₄]
  rw [add_mul,one_mul]
  linarith only [(abs_le.mp h).2,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary.Measured
end
