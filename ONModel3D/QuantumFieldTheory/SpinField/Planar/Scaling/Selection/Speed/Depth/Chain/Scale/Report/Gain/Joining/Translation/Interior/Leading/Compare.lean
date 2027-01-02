module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading.Forward

/-! Compare a generated finite-volume reading with any continuous observation agreeing at zero. This comparison allows a different observation at every support. -/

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

theorem compare (hd : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hs : 0 < s) (hb : exp (2*charge B δ η θ*s) ≤ 3/2)
    (hc : 0 ≤ C) (hh : 0 ≤ H) (hr : δ⁻¹*H*s ≤ 1/2)
    (hx : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, u t j ∈ grade D.used j)
    (hu : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, ‖u t j‖ ≤ C*H^j) (m : ℕ)
    {v : ℝ → Table.Map W} (hv : ContinuousAt v 0)
    {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    (he : ∀ᶠ t in l, N.eval _ (u t m) (v 0) = N.eval _ (u t m) (T θ 0)) :
    Tendsto (fun t => divided T θ (u t) m t - ↑(N.eval _ (peel (u t) m t) (v t)))
      l (𝓝 0) := by
  have hf := forward hd hq hg hs hb hc hh hr hx hu m
  let L := fun t => (N.eval _).flip (v t)
  have hL : ContinuousAt L 0 := ((N.eval W).flip.continuous.continuousAt).comp hv
  have h₁ := tends hc hh hu hL m
  have h₂ := (Complex.continuous_ofReal.tendsto _).comp h₁
  change Tendsto (fun t => ↑(N.eval _ (peel (u t) m t) (v t) - N.eval _ (u t m) (v 0)))
    (𝓝 0) (𝓝 (↑(0:ℝ):ℂ)) at h₂
  simp only [Complex.ofReal_sub,Complex.ofReal_zero] at h₂
  have h₃ := (hf.sub h₂).mono_left hl
  rw [sub_zero] at h₃
  refine h₃.congr' ?_
  filter_upwards [he] with t ht
  rw [ht,sub_sub_sub_cancel_right]

theorem evaluated (hc : 0 ≤ C) (hh : 0 ≤ H) (hx : ∀ j, ‖u t j‖ ≤ C*H^j)
    (ht : H*|t| ≤ 1/2) (hn : ∀ j < m, u t j = 0) (v : Table.Map W) :
    ↑(N.eval _ (∑' j, t^j • u t j) v) =
      (t:ℂ)^m * ↑(N.eval _ (peel (u t) m t) v) := by
  rw [original hc hh hx ht hn,map_smul,_root_.smul_apply,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading
end
