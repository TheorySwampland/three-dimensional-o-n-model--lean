module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Orbit.Alphabet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Move the projected initial letters by the dimension read on the same slot, and use the attracting branch there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary

open Filter Network Network.Flow
open Letter.Period.Magnetic
open Flow.Slot (Mass Gauge dimension)
open Planar.Recovery.Letter.Restart.Symmetry (Group3)
open Reference (Reader)
open scoped Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u Δ σ q : ℝ} {m : ℕ}
    {S : Letter.Period.Magnetic.Report.Step F u Δ σ m A Θ} {o : F.Tables}
    {ρ : Group3 →* Equiv.Perm A} {G : Initial.Layout F u q}
    {U : Table.Map F.Tone → A → Mass F u} {T : Reader A}
    {Y : ℝ → A → Mass F u}

local notation "prj₀" => Initial.Orbit.project (F := F) (u := u) ρ

theorem Attracts.moving (h : Attracts S (Initial.Orbit.project ρ) (Initial.Orbit.project ρ (Y Δ)) U)
    (hg : Gauge o S.η Δ) (hb : S.op.base = F.slice o S.η.width)
    (hY : AnalyticAt ℝ Y Δ) (hσ : 0 < σ) (hΔ : 0 < Δ)
    (hs : Δ + 4*σ < 3/2) (hl : Placement.loss F S.η.val ≤ σ)
    (hr : ∀ d, |d-Δ| ≤ σ → Initial.Moving.Certified G S.η d (Y d) T) :
    ∀ᶠ x in 𝓝 S.op.base, ∀ d, dimension o S.η x = d →
      Initial.Admissible F S.η d ∧ Initial.Moving.Certified G S.η d (Y d) T ∧
        Tendsto (fun n => (S.action prj₀ x)^[n] (prj₀ (Y d))) atTop (𝓝 (U x)) := by
  have hv : AnalyticAt ℝ (dimension o S.η) S.op.base := hb.symm ▸ hg.dimension_analytic
  have hz : dimension o S.η S.op.base = Δ := hb.symm ▸ hg.height
  have ha := (hY.comp_of_eq hv hz).continuousAt
  have ht := h (prj₀ ∘ Y ∘ dimension o S.η) ((prj₀).continuous.continuousAt.comp ha)
    (by simp only [Function.comp_apply,hz])
  have he := hv.continuousAt.tendsto
  rw [hz] at he
  filter_upwards [ht,he.eventually (Metric.closedBall_mem_nhds Δ hσ)] with x h₁ h₂ d rfl
  rw [Real.dist_eq] at h₂
  exact ⟨⟨Δ,σ,hl,by positivity,by linarith only [hσ,hs],h₂⟩,hr _ h₂,h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary
end
