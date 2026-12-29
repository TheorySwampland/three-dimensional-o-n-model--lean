module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! The magnetic amplitude, dimension range and exponential moment
bounds all come from the fixed probe law. The probability measure used
for the time-zero vectors is kept in its original probe unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Critical.Interaction MeasureTheory Set Filter
open NonGaussian (betaChi)
open Rigid (line normalizedLaw)
open Recovery.Plane (space)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {μ : FieldLaw 2} {p : RealTest} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hs : Scales μ Δ)

include hν hS hp hμ hs in
theorem calibrate :
    Δ ∈ Ioo (0:ℝ) (3/2) ∧
    Stress.UnitCovariance (μ.map fun ω => (Real.sqrt (line μ 1))⁻¹ • ω) Δ ∧
    FirstZero.RegularLaw (normalizedLaw μ) := by
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨ha,hb,hc,he⟩ := hg.calibrated hν hS hp hμ hs
  exact ⟨⟨by linarith only [ha,hg.gap],by linarith only [hb,hg.gap]⟩,he,
    (Rigid.normalized_regular hν hS hp hμ hc).1⟩

def source (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hs : Scales μ Δ) :
    ℝ → space μ :=
  let h := calibrate hν hS hp hμ hs
  state h.2.1 h.2.2 h.1

def freeEnergy (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hs : Scales μ Δ) : ℝ → ℝ :=
  free (calibrate hν hS hp hμ hs).2.1

theorem source_zero : source hν hS hp hμ hs 0 = Recovery.Plane.vacuum μ :=
  state_zero _ _ _

theorem freeEnergy_zero : freeEnergy hν hS hp hμ hs 0 = 0 :=
  free_zero _

theorem source_norm (T : ℝ) : ‖source hν hS hp hμ hs T‖ = 1 := by
  have hn := law_ne_zero_of_second (cluster_unit hν hS hp hμ).2
  obtain ⟨a,ha,hl⟩ := hμ
  exact norm_state _ _ _ hν hS ha hl hn T

theorem freeEnergy_deriv (T : ℝ) :
    let X := whole (calibrate hν hS hp hμ hs).2.1
    HasDerivAt (freeEnergy hν hS hp hμ hs)
      ((∫ ω, X ω * Real.exp (T * X ω) ∂μ.toMeasure) /
        Real.exp (freeEnergy hν hS hp hμ hs T)) T := by
  have h := calibrate hν hS hp hμ hs
  obtain ⟨_,_,hl⟩ := hμ
  exact free_deriv h.2.1 h.2.2 h.1 (Recovery.Plane.mirror_preserving hν hS hl) T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
