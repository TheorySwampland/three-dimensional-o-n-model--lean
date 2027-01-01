module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Series

/-! The terminal value of a history is defined by its convergent
series. Only the truncation identity for the actual tested quantity
remains, with no probability assumption on the nonzero terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Stationary

open MeasureTheory Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Real (exp)
open Initial (Truncation Margin cap goal)
open Activation (Record)
open Activation.Record (Reading Test ceiling vacuum charge series)
open scoped Topology

variable {κ : Type} {F : Frame κ}
    {η θ : Wide} {B : ℝ} {δ r y t b C χ : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {n d a : ℕ} {g : (I → Z) → ℝ}
    {σ : Type} {M : Layout σ} {J : Finset σ} {c ε x z v : ℝ}

def Evaluated (μ : Measure Ω) (Q : Ω → I → Law Z)
    (g : (I → Z) → ℝ) (x v b χ B r y : ℝ) (d n : ℕ) :=
  ∃ (κ W : Type) (_hW : MeasurableSpace W) (F : Frame κ)
    (η θ : Wide) (A c t : ℝ) (X : Finset Site)
    (D : Record F W η θ A X) (T : Reading W) (w : W),
    χ = Pairing.exponent F η c ∧ B = ceiling θ ∧
    D.Test T c μ Q g ∧ D.used w = 0 ∧ D.graph w = empty ∧ X.card ≤ n ∧
    2*charge A b η θ*|t| ≤ r ∧
    Approaches (atTop : Filter ℕ) x (series T θ (vacuum θ w) t) (cap B r n * v^χ) y r d n

theorem Evaluated.result (h : Evaluated μ Q g x (q.mean g) b χ B r y d n)
    (hr : Margin d C B (goal c ε) y r) (hi : Cut.Request M a c ε J δ)
    (hn : (n:ℝ)+1 ≤ C*J.card) (hc : exp r ≤ 3/2)
    (hq : Base μ Q q b) (hg : ∀ i, g i ∈ Set.Icc 0 1) :
    |x - q.mean g| ≤ δ/8 * (q.mean g)^χ := by
  obtain ⟨κ,W,hW,F,η,θ,A,C₁,t,X,D,T,w,rfl,rfl,ht,hw,he,hx,hp,hu⟩ := h
  exact estimate hr hi hn hq hg ht hw he hx hc hp
    (ht.hasSum hq hg _ (Activation.Record.vacuum_mem hw) hc hp) hu

end Physical.Stationary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
