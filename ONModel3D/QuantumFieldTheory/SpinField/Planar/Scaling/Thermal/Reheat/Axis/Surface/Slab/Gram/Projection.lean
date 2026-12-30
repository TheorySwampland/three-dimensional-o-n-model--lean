module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Gram.Slide
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Markov
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Step

/-! Conditional independence identifies the pair of two displaced time-face projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Gram

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Stiffness.Markov (level lower upper reindex mirror mirror_apply)
open CenterPlane
open Recovery.Plane (face face_le)
open Reheat.Axis.Surface.Plane (Whole shift_preserves)

local notation "pastInfo" => observed 2 (lower 0 0)
local notation "nextInfo" => observed 2 (upper 0 0)
variable (β : Band)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)
local notation "E" => lpMeas ℂ ℂ face 2 μ
local notation "V" => lpMeas ℂ ℂ nextInfo 2 μ

def turn : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _
    (Stiffness.Markov.mirror_preserving (Plane.positive β) (Plane.phase β) 0 0)

theorem turn_ae (x : Lp ℂ 2 μ) : ⇑(turn β x) =ᵐ[μ] x ∘ reindex (mirror 0 0) :=
  Lp.coeFn_compMeasurePreserving _ _

private theorem past {u : Lp ℂ 2 μ} (hu : u ∈ V) :
    turn β u ∈ lpMeas ℂ ℂ pastInfo 2 μ := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hu
  have hp := Plane.reflected β
  have hm : Measurable[pastInfo] (g ∘ reindex (mirror 0 0)) := by
    apply measurable_observed
      ((hg.measurable.mono (observed_le 2 (upper 0 0)) le_rfl).comp hp.measurable)
    intro σ τ h
    apply dependsOn_of_observed hg.measurable
    intro j hj
    apply h
    change mirror 0 0 j 0 ≤ 0
    simpa only [mirror_apply,mul_zero,zero_sub,neg_nonpos] using (show 0 ≤ j 0 from hj)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm.stronglyMeasurable,
    (turn_ae β u).trans (hp.quasiMeasurePreserving.ae_eq_comp hx)⟩

theorem half_pair {u v : Lp ℂ 2 μ} (hu : u ∈ V) (hv : v ∈ V) :
    inner ℂ ((E).starProjection u) v = inner ℂ (turn β u) v := by
  let : Fact (pastInfo ≤ inferInstanceAs (MeasurableSpace Config)) := ⟨observed_le 2 (lower 0 0)⟩
  let L := lpMeas ℂ ℂ pastInfo 2 μ
  have he : L.starProjection v = (E).starProjection v := Plane.lower_projection β hv
  have hh : turn β ((E).starProjection v) = (E).starProjection v :=
    Plane.reflect_fixed β ((E).orthogonalProjectionOnto v)
  rw [Submodule.inner_starProjection_left_eq_right,← (turn β).inner_map_map,hh,← he,
    ← Submodule.inner_starProjection_left_eq_right,L.starProjection_eq_self_iff.mpr (past β hu)]

/-- A spatially displaced pair on the initial time face is the ordinary
pair on the whole lattice with the first future reflected into the past. -/
theorem row_pair {z : Site} (hz : z 0 = 0) {u v : Lp ℂ 2 μ} (hu : u ∈ V) (hv : v ∈ V) :
    inner ℂ ((E).starProjection u) (slide β z ((E).starProjection v)) =
      inner ℂ (turn β u) (slide β z v) :=
  (remove_right β hz ((E).orthogonalProjectionOnto u) v).trans
    (half_pair β hu (slide_future β hz hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Gram
end
