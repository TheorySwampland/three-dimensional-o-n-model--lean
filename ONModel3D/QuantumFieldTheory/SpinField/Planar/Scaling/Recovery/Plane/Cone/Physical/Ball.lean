module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical

/-! An observable supported on a ball of half the target radius
stays in the target local algebra for nearby translation parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (nested_le Hilbert localNet localNet_mono)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Modular.Table (translation)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "M" => localNet hν (nested_le U hW) ht
local notation "L" => shift hν hW ht

theorem move_ball (a c : ℂ) {r : ℝ} (hr : 0 < r) {Y : H →L[ℂ] H}
    (hY : Y ∈ M (Metric.ball a (r/2))) :
    ∀ᶠ y in 𝓝 (c-a), L y * Y * L (-y) ∈ M (Metric.ball c r) := by
  filter_upwards [Metric.ball_mem_nhds (c-a) (half_pos hr)] with y hy
  have hsub : Metric.ball a (r/2) ⊆ (· + y) ⁻¹' Metric.ball c r := by
    intro z hz
    change dist (z+y) c < r
    have hc : dist (a+y) c = dist y (c-a) := calc
      _ = dist (a+y) (a+(c-a)) := by rw [add_comm a (c-a),sub_add_cancel]
      _ = _ := dist_add_left _ _ _
    calc
      _ ≤ dist (z+y) (a+y) + dist (a+y) c := dist_triangle _ _ _
      _ = dist z a + dist y (c-a) := by rw [dist_add_right,hc]
      _ < r/2 + r/2 := add_lt_add hz hy
      _ = r := add_halves r
  have hcov := spatial hν hW ht y (Metric.ball c r) Metric.isOpen_ball
  have hmem := (conjugate_le.mp hcov.le) ((localNet_mono hν (nested_le U hW) ht hsub) hY)
  have h := mem_conjugate.mp hmem
  change (Physical.translation hν hW ht).op (plane y) * Y *
    (Physical.translation hν hW ht).op (-(plane y)) ∈ M (Metric.ball c r) at h
  have hn : -(plane y) = plane (-y) := by simp [UniqueCFT.Geometry.Pulse.plane]
  rw [hn,translation_plane,translation_plane] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
