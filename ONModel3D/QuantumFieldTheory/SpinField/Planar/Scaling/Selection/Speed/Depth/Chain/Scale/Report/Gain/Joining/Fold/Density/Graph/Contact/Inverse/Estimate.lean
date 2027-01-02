module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Calibration
import Mathlib.Tactic.Linarith

/-! The shell orbit at the actual reference point is stable. The same two-color readout supplies both fixed-space separation and the normalization rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Critical Filter Network
open Network.Flow (Frame Wide Tuning Realization Channel radial Weight)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit)
open scoped Classical InnerProductSpace Topology _root_.Ring

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1536

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables}
    {Q : FieldLaw 2} {Δ : ℝ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}

local notation "K₀" => normalizedKernel Q
local notation "T₀" => radial K₀ Δ F.ratio.val
local notation "V₀" => Flow.reference K₀ Δ k F.protect F.ratio.val
local notation "X₀" => (κ ⊕ Fin 2) → ℝ
variable (a : Realization F N (normalizedKernel Q) Δ k f g D)
    (c : Flow.Control (radial (normalizedKernel Q) Δ F.ratio.val) f g D (F.ratio.val^3))
    (s : F.Solvable ι N r o (Flow.reference (normalizedKernel Q) Δ k F.protect F.ratio.val))
    {e : (Fin 2 → ℝ) →L[ℝ] space Q Δ}

open Stress.Fusion.Odd
open Stress.Insertion.Radial (UnitRadius)

include a c in
omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem estimate (z : Flow.Spectrum Q Δ) (hn : N.normal = Flow.Joint.Density.normal g) :
    ∃ e : (Fin 2 → ℝ) →L[ℝ] space Q Δ,
      (∀ d, e (Pi.single d 1) = F.pointFactor N Δ • Magnet.state K₀ Δ d) ∧
      ∃ C ≥ (1:ℝ), ∃ γ₀ ∈ Set.Ioo (0:ℝ) 1, ∀ γ ∈ Set.Icc γ₀ 1,
        Laurent.Bound (offset F.long)
          (labeled (kernel (F.ratio.val^Δ • T₀) f g D e (normal N.normal))) γ C := by
  have hB : 1 < F.ratio.val := by linarith only [a.fit.protect,a.fit.ratio_ge]
  obtain ⟨e,_,hc,he,_⟩ := z.point_channel hB c (F.pointFactor_pos N Δ)
  have hr : UnitRadius F.ratio.val⁻¹ :=
    ⟨inv_pos.mpr F.ratio.property,inv_le_one_of_one_le₀ hB.le⟩
  have hp : ∀ x, 0 ≤ ⟪x,(F.ratio.val^Δ • T₀) x⟫_ℝ := by
    intro x
    rw [_root_.smul_apply,real_inner_smul_right]
    exact mul_nonneg (Real.rpow_pos_of_pos F.ratio.property Δ).le
      (Stress.Insertion.Radial.flow_nonneg z.system.geometry.conformal z.system.geometry.bounded hr x)
  have hi (w : Fin 2 → ℝ) (h : normal N.normal (g (e w)) = 0) : w = 0 := by
    apply Flow.Joint.Density.separates hc he w
    intro d
    rw [← hn,← normal_apply,h]
    rfl
  obtain ⟨C,hC,γ₀,hγ₀,h⟩ := stability hc hp hi F.long
  exact ⟨e,he,C,hC,γ₀,hγ₀,fun γ hγ => labeled_bound (h γ hγ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
