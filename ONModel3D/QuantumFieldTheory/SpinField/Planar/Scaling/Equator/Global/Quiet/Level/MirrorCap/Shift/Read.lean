module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Exhaust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Fixed

/-! Identify both terms of the displacement as limits of nonnegative
windows. This lets each term use its own two-point estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction (radius)
open Sphere (weight_pos weight_integrable smooth_weight weight_le)
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Annulus renaming move → shiftField
open Sphere (half test)

variable {Q : FieldLaw 2} {c Δ s : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun ω => c • ω) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (hv : MeasurePreserving (shiftField (tick s)) Q.toMeasure Q.toMeasure)

theorem dimension {Δ : ℝ} (hΔ : Δ ∈ Ioo (0:ℝ) 1) : Δ ∈ Ioo (0:ℝ) (3/2) :=
  ⟨hΔ.1,hΔ.2.trans (by norm_num)⟩

include hΔ in
theorem split_reading (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ D B : Lp ℝ 2 Q.toMeasure,
      DensityReads hu (tail (3-Δ) s) D ∧ DensityReads hu (strip (3-Δ) s) B ∧
      Mean.moved hu hv - half hu = D - B := by
  have hd := difference_exhaust hΔ hs
  have hb := band_exhaust Δ s
  obtain ⟨D,hD⟩ := hd.exists_limit hu (dimension hΔ)
  obtain ⟨B,hB⟩ := hb.exists_limit hu (dimension hΔ)
  refine ⟨D,B,⟨_,_,hd,hD⟩,⟨_,_,hb,hB⟩,?_⟩
  have h₁ := (Disk.half_reads hu (dimension hΔ)).limit (dimension hΔ) (together_exhaust Δ hs.1)
  have h₂ : Tendsto (fun n => reading hu (Mean.shifted (tick s) (test (3-Δ) n))) atTop
      (𝓝 (Mean.moved hu hv)) := Mean.moved_limit hu (dimension hΔ) hv
  refine tendsto_nhds_unique_of_eventuallyEq (h₂.sub h₁) (hD.sub hB) (.of_forall fun n => ?_)
  dsimp only
  rw [reading_sub,reading_sub,difference,sub_add_eq_sub_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift
