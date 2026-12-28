module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Signal

/-! Use the original susceptibility unit. The normalized channel
height stays below two directly on the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open Chain.Marked (height height_bound Setting radial)
open Chain.Variation (ModestAt)

variable {ν : Grid.Law} {n : ℕ} {h : ℝ}

theorem susceptibility_eq (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hn : 0 < n) :
    (varianceUnit ν hg (mesh n)).val ^ 2 * boxSum ν n = (n : ℝ) ^ 3 := by
  have hm : meshRadius (mesh n) = n := by
    simp only [meshRadius, Response.mesh_val hn, inv_inv, Nat.floor_natCast,
      max_eq_right (show 1 ≤ n from hn)]
  have hu : (amplitude ν n) ^ 2 * ((n : ℝ) ^ 3 * boxSum ν n) = 1 :=
    amplitude_sq_mul hg hn
  change (amplitude ν (meshRadius (mesh n)) / (mesh n).val ^ 3) ^ 2 * boxSum ν n = _
  rw [hm, Response.mesh_val hn, inv_pow, div_inv_eq_mul]
  linear_combination (n : ℝ) ^ 3 * hu

theorem height_le (hν : IsFreeBoundaryState betaChi ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (hn : 0 < n) (hh : 0 < h) (hu : 128 * h ≤ 1) :
    height ν (varianceUnit ν hg) n h ≤ 2 := by
  refine height_bound hν hn hh hu (A := 1) ?_ ?_
  · rw [mul_one]
    exact pow_le_one₀ hh.le (by linarith only [hu])
  · rw [susceptibility_eq hg hn, one_mul]

theorem setting {W : Grid.Window} {k L : ℕ} {D : ℝ}
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hn : 0 < n) (hh : 0 < h) (hu : 128 * h ≤ 1)
    (he : 1 ≤ h * Real.exp L)
    (hs : Chain.Report.Schedule ν W k (n * h) D L)
    (ho : ModestAt W k L) (hr : Chain.Report.floorCost radial 4 ≤ L)
    (hr' : ModestAt radial 4 L) :
    Setting ν W (varianceUnit ν hg) k n h D L :=
  ⟨hn, hh, by linarith only [hu], he, hs, ho, hr, hr',
    height_le hs.control.free hg hn hh hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
