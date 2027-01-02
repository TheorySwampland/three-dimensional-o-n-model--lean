module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading.Variation

/-! The leading reverse coefficient is seen through the original measurement at zero. No agreement of higher forward velocities is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading

open Finset Filter Metric
open scoped Classical Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : ℕ → E} {C H s t : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

open Network Network.Flow MeasureTheory
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation (Record grade)
open Shield.Frontier.Letter.Activation.Record (Reading divided continuation charge)
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Shield.Frontier.Letter.Pairing (exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site}
    {D : Record F W η θ B X} {T : Reading W} {δ : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c : ℝ} {g : (I → Z) → ℝ}
    {u : ℝ → ℕ → N W}

theorem at_zero (T : Reading W) (θ : Wide) (x : ℕ → N W) (m : ℕ) :
    divided T θ x m 0 = ↑(N.eval _ (x m) (T θ 0)) := by
  rw [divided,tsum_eq_single 0,add_zero,pow_zero,mul_one,continuation,tsum_eq_single 0]
  · rw [pow_zero,mul_one]
  · exact fun i hi => by rw [zero_pow hi,mul_zero]
  exact fun i hi => by rw [zero_pow hi,mul_zero]

theorem forward (hd : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hs : 0 < s) (hb : exp (2*charge B δ η θ*s) ≤ 3/2)
    (hc : 0 ≤ C) (hh : 0 ≤ H) (hr : δ⁻¹*H*s ≤ 1/2)
    (hx : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, u t j ∈ grade D.used j)
    (hu : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, ‖u t j‖ ≤ C*H^j) (m : ℕ) :
    Tendsto (fun t => divided T θ (u t) m t - ↑(N.eval _ (u t m) (T θ 0))) (𝓝 0) (𝓝 0) := by
  let K := 2*(4*(2*(q.mean g)^(exponent F η c)*(δ⁻¹)^0*C)*(δ⁻¹*H)^m*
    exp (2*charge B δ η θ*s*X.card))
  simp only [← at_zero]
  refine variation (f := fun t => divided T θ (u t) m) (C := K) hs ?_
  filter_upwards [hx,hu] with t hx' hu'
  have hp := hd.divided hq hg le_rfl hs hb (u t) m
    (l := 0) (fun j => by rw [zero_add]; exact hx' j) hh hc hu' hr
  exact ⟨hp.1,fun z hz => (hp.2 z hz).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading
end
