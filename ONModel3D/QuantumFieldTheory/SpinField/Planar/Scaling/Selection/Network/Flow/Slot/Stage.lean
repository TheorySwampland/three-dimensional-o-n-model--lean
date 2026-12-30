module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Replacement
import Mathlib.Tactic.Linarith

/-! A single measured calibration supplies the analytic local replacement for every sufficiently narrow cube and spectral window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Critical
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (low)
open Mobius.Table (Kit)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Filter
open scoped Topology

variable {κ ι : Type} [Fintype κ] [Fintype ι] [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ : ℝ} {s : Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {b : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {F : Frame κ} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ} {D : Block κ}

/-- The table at the reference law in the given calibration. -/
abbrev table (t : Calibration s e b y F N k f g D) : F.Tables :=
  baseline F.period t.valid.sound F.cost_pos t.bound

theorem stage (t : Calibration s e b y F N k f g D) {σ u : ℝ} {η : Wide}
    (hσ : 0 < σ) (hs : Δ + 4*σ < 3/2) (he : low Q Δ (Δ+4*σ) = low Q Δ Δ)
    (hl : 1/3 ≤ u) (hu : u < 1/2) (hη : η.val ≤ 1/10) :
    Room F u η (F.ratio.val^(Δ+2*σ)) ∧
      SpectralWindow (table t) η Δ (F.ratio.val^(Δ+2*σ)) := by
  let B := F.ratio.val
  have hb : 1 < B := one_lt_pow₀ F.period_gt F.long_pos
  have hb₀ := one_pos.trans hb
  have hl₁ : B^Δ < B^(Δ+2*σ) :=
    Real.rpow_lt_rpow_of_exponent_lt hb (by linarith only [hσ])
  have hl₂ : B^(Δ+2*σ) < B^(Δ+4*σ) :=
    Real.rpow_lt_rpow_of_exponent_lt hb (by linarith only [hσ])
  have hγ := Real.rpow_pos_of_pos hb₀ (Δ+2*σ)
  have hL : B^(Δ+2*σ) ≤ B^3 := by
    have h₃ := Real.rpow_le_rpow_of_exponent_le hb.le (show Δ+4*σ ≤ 3 by linarith only [hs])
    rw [Real.rpow_ofNat] at h₃
    exact hl₂.le.trans h₃
  have ht := radial_unit s hb (show 0 ≤ Δ+4*σ by linarith only [hσ,s.positive]) he hl₁ hl₂
  exact ⟨⟨t.valid.fit,hu,hl,hη,hγ,hL⟩,gauge η t.valid t.solution.steady,hl₁,
    denominator_unit η t.valid t.solution.steady t.control hγ.le hL ht⟩

variable {u γ : ℝ} {η : Wide} {o : F.Tables}

theorem common (h : Room F u η γ) (p : Placement F u) (v : SpectralWindow o η Δ γ) (m : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ x ∈ Metric.ball (F.slice o η.width) ρ,
      AnalyticAt ℝ (h.first p o m) x ∧ 0 < factor o η x ∧
      AnalyticAt ℝ (dimension o η) x ∧
      ∀ n, AnalyticAt ℝ (h.residual p o n) x ∧ ‖h.residual p o n x‖ ≤ C * (γ⁻¹)^n := by
  obtain ⟨R,C,hR,hC,hb⟩ := h.uniform p o (inverse_at η v.unit)
  have ha := (h.first_analytic p o v.gauge v.unit m).eventually_analyticAt
  have hp := v.gauge.analytic.continuousAt.eventually (lt_mem_nhds v.gauge.positive)
  have hd := v.gauge.dimension_analytic.eventually_analyticAt
  obtain ⟨ρ,hρ,hx⟩ := Metric.eventually_nhds_iff_ball.mp
    (ha.and (hp.and (hd.and (Metric.ball_mem_nhds _ hR))))
  refine ⟨ρ,C,hρ,hC,fun x hxx => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx x hxx
  exact ⟨h₁,h₂,h₃,hb x h₄⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
