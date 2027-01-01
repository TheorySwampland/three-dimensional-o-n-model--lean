module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Lower
import Mathlib.Tactic.Ring

/-! Divide the local marked observation by the local bare price on a common disk. The two chart spaces need not coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory Metric
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Pairing (exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l m n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c : ℝ} {g : (I → Z) → ℝ}
    {H M : ℝ} {x : ℕ → N W} {z : ℂ}

theorem Decoupled.quotient_on (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hr : 0 < r)
    (hc : exp (2*charge B δ η θ*r) ≤ 3/2)
    (hx : ∀ j, x j ∈ grade D.used j)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hp : ∀ j, ‖x j‖ ≤ M*H^j)
    (hd : δ⁻¹*H*r ≤ 1/2) (hn : X.card ≤ n) (hm : m ≤ k)
    {α : ℂ → ℂ} (hα : AnalyticOnNhd ℂ α (ball (0:ℂ) r) ∧
      ∀ z ∈ ball (0:ℂ) r, 1/2 < ‖α z‖) :
    AnalyticOnNhd ℂ (fun z => Record.divided T θ x m z / α z) (ball (0:ℂ) r) ∧
      ∀ z ∈ ball (0:ℂ) r, ‖Record.divided T θ x m z / α z‖ ≤ 2 * price_on δ H M k n := by
  have hs := h.paid_on hq hg hr hc hx hH hM hp hd hn hm
  refine ⟨fun z hz => (hs.1 z hz).div (hα.1 z hz) ?_,fun z hz => ?_⟩
  · exact norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans (hα.2 z hz))
  have hu := hs.2 z hz
  rw [norm_div]
  exact (div_le_div₀ ((norm_nonneg _).trans hu) hu
    (by norm_num : (0:ℝ) < 1/2) (hα.2 z hz).le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
