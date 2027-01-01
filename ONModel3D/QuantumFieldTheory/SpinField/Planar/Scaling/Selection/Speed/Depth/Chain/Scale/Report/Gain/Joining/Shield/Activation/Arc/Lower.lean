module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Positive
import Mathlib.Tactic.Linarith

/-! Use the local vacuum only. Its complex continuation stays away from zero on a disk chosen for the local cardinality. -/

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

theorem common_disk (B δ H : ℝ) (η θ : Wide) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ exp (2*charge B δ η θ*r) ≤ 3/2 ∧
      δ⁻¹*H*r ≤ 1/2 ∧ Initial.variation (ceiling θ) (2*charge B δ η θ*r) n < 1/2 := by
  have ht : Tendsto (fun t : ℝ => δ⁻¹*H*t) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).const_mul (δ⁻¹*H)
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, exp (2*charge B δ η θ*|t|) ≤ 3/2 ∧
      δ⁻¹*H*t ≤ 1/2 ∧ Initial.variation (ceiling θ) (2*charge B δ η θ*|t|) n < 1/2 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [vacuum_radius (ceiling θ) (2*charge B δ η θ) n,
      ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht₁ ht₂
    exact ⟨ht₁.1,le_of_lt ht₂,ht₁.2⟩
  obtain ⟨r,h₁,h₂⟩ := (h.and self_mem_nhdsWithin).exists
  have hr : 0 < r := h₂
  rw [abs_of_pos hr] at h₁
  exact ⟨r,hr,h₁⟩

theorem Decoupled.vacuum_disk (h : D.Decoupled T c μ Q (fun _ => 1))
    (hq : Base μ Q q δ) (hn : X.card ≤ n) (hr : 0 < r)
    (hc : exp (2*charge B δ η θ*r) ≤ 3/2)
    (hv : Initial.variation (ceiling θ) (2*charge B δ η θ*r) n < 1/2)
    {w : W} (hw : D.used w = 0) (he : D.graph w = empty) :
    AnalyticOnNhd ℂ (continuation T θ (vacuum θ w)) (ball (0:ℂ) r) ∧
      ∀ z ∈ ball (0:ℂ) r, 1/2 < ‖continuation T θ (vacuum θ w) z‖ := by
  have hg : ∀ _ : I → Z, (1:ℝ) ∈ Set.Icc 0 1 := fun _ => ⟨zero_le_one,le_rfl⟩
  refine ⟨(h.regular hq hg hn _ (vacuum_mem hw) hr hc).1.analyticOnNhd isOpen_ball,
    fun z hz => ?_⟩
  have ht := (h.empty_change hq hn hc (mem_ball_zero_iff.mp hz).le hw he).trans_lt hv
  have hl := norm_sub_norm_le (1:ℂ) (continuation T θ (vacuum θ w) z)
  rw [norm_one,norm_sub_rev] at hl
  linarith only [ht,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
