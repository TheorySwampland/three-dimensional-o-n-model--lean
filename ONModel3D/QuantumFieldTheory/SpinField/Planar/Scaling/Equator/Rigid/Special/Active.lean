module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Reading

/-! The strain vanishes off the active cells for any values of the
constant velocities in the marked neighborhoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Selection.Observation.Estimate
open Ward
open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Stress Stress.Fixed.Construction QFTInfra.Foundation
open Equator.Trace.Source.Local.Report
open Discrete.Common Ward.Stream
open Discrete (moment Raw)
open Response (mesh)

variable {m n M r : ℕ} {x : Fin m → Site} {A : Stokes.Potential} {w : ℝ}

theorem reading_active {v : Fin m → Point 2} (hw : 0 ≤ w)
    (ht : External.Region A (Detector.point (mesh n) ∘ x) v n w (active M r x))
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Raw) (l : Fin m → Fin 2)
    (z : Fin m → Site) :
    reading ν (mesh n) U l z M A =
      ∑ y ∈ active M r x, moment ν l z (fun ω =>
        contraction (Stress.strain (Stokes.velocity A) (Detector.point (mesh n) y)) (U ω)) y := by
  symm
  refine Finset.sum_subset (active_subset M r x) ?_
  intro y _ hy
  obtain ⟨c,hc⟩ := ht.flat y hy
  have he : Stress.strain (Stokes.velocity A) (Detector.point (mesh n) y) = 0 :=
    Stream.strain_zero (by positivity : 0 ≤ 2*w) hc
  rw [he]
  simp [moment,contraction,QFTInfra.LatticeMaximalCorrelation.shift]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
