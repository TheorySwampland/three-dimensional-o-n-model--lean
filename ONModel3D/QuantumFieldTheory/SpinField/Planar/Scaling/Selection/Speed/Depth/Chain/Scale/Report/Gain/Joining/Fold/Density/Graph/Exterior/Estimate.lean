module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Laurent.Estimate
import Mathlib.Tactic.Linarith

/-! Uniform two-sided stability for the actual far coefficients, selected at the reference pairing before any accuracy or cutoff is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Critical Filter Network
open Network.Flow (Frame Tuning Spectrum Realization Channel radial)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (UnitRadius)
open Mobius.Table (Kit state)
open scoped Classical InnerProductSpace Topology _root_.Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables}
    {Q : FieldLaw 2} {Δ : ℝ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}

local notation "K₀" => normalizedKernel Q
local notation "T₀" => radial K₀ Δ F.ratio.val
local notation "V₀" => Flow.reference K₀ Δ k F.protect F.ratio.val
local notation "W₀" => (κ ⊕ Fin 1) → ℝ
set_option maxHeartbeats 2500000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 1024

theorem estimate (a : Spectrum Q Δ)
    (h : Realization F N (normalizedKernel Q) Δ k f g D)
    (c : Flow.Control (radial (normalizedKernel Q) Δ F.ratio.val) f g D (F.ratio.val^3))
    (s : F.Solvable ι N r o (Flow.reference (normalizedKernel Q) Δ k F.protect F.ratio.val)) :
    ∃ C ≥ (1:ℝ), ∃ γ₀ ∈ Set.Ioo (0:ℝ) 1, ∀ γ ∈ Set.Icc γ₀ 1,
      Laurent.Bound (shift F.long) (line s) γ C := by
  have hB : 1 < F.ratio.val := by linarith only [h.fit.protect,h.fit.ratio_ge]
  obtain ⟨e,_,hc,he,_⟩ := a.vacuum_channel hB c
  rw [one_smul] at hc
  have hn := vacuum_onto h c s hc
  have hr : UnitRadius F.ratio.val⁻¹ :=
    ⟨inv_pos.mpr F.ratio.property,inv_le_one_of_one_le₀ hB.le⟩
  have hp : ∀ x, 0 ≤ ⟪x,T₀ x⟫_ℝ :=
    Stress.Insertion.Radial.flow_nonneg a.system.geometry.conformal a.system.geometry.bounded hr
  obtain ⟨ρ,hρ,hs⟩ := decay hc (normalization N.vacuum) F.long
  rw [line,bridge_reference h c s,vacuum_reference h s he]
  exact Laurent.estimate _ _ hρ hs (trivial hc hp hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
