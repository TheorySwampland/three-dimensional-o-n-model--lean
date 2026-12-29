module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The axial power fixes the magnetic unit used in the reflected word comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open ConformalFieldTheory.Ward (RealTime)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {q : ℝ}

/-- The exact axial power calibrates both real components of the same law. -/
theorem calibrated_of_power (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hy : 0 < line Q 1)
    (he : ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q)) : Calibrated Q (q/2) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  apply hg.unit_covariance hν hS hp hQ hy
  intro r hr
  simpa only [show -2*(q/2) = -q by ring] using he r hr

/-- A reconstructed law with the reflected comparison is primary at the axial dimension. -/
theorem primary_of_power (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hlo : 1 < q) (hhi : q < 3/2)
    (hy : 0 < line Q 1) (he : ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q))
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {D₀ : Set (Point 2)} {a : Point 2}
    (hM : Reconstructs Q M W)
    (h : Projection.Comparison W (q/2) (line Q 1) Projection.Inversion.region D₀)
    (h₀ : D₀ ∈ 𝓝 a) (hsub : D₀ ⊆ Projection.Inversion.region) :
    (∀ n l, RealTime (q/2) (W n l)) ∧ Scales Q (q/2) ∧ Law.dimension p Q = q/2 ∧
      (∀ t, timeAct p t Q = Q) ∧ Conformal (Magnetic.kernel Q) (q/2) ∧ Q ∈ primaryLaws ν S p := by
  have hu := calibrated_of_power hν hS hp hQ hy he
  obtain ⟨ht,hs,hd,hf,hc⟩ := h.fixed_of_chart hM hu hy (by linarith only [hlo])
    (by linarith only [hhi]) h₀ hsub hν hS hp hQ
  exact ⟨ht,hs,hd,hf,hc,hQ,q/2,hs,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
