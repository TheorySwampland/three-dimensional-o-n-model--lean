module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Heat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Limit

/-! Every separated radial realization of a magnetic cluster satisfies
the same determinant estimate. Its extension to collisions is immaterial
because each entry has a strict separation between the two words.
Only critical magnetic data enter the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured

open Critical MeasureTheory Filter Set
open NonGaussian (betaChi)
open Thermal
open Equator.Rigid (normalizedKernel)
open Selection.Threshold Selection.Threshold.Transport
open Stress Stress.Insertion.Radial
open Stress.Fixed.Construction.Visible
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    {Q : FieldLaw 2} {D : ℝ} {μ : Crossing.Spectrum}

theorem endpoint (d : Bond.Radial Q D μ) :
    Endpoint.pairing (normalizedKernel Q) D = Endpoint.pairing d.K D := by
  funext n a b
  have ht : 0 < (1/256:ℝ)^n := by positivity
  have hu : (1/256:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact congrArg (energy D b.length ((1/256:ℝ)^n) * ·)
    (Bond.Stationary.normalized d (Fin.append a.label b.label)
      (Endpoint.joint_distinct a b ht hu))

include hν hS hp

theorem count :
    ∃ C ≥ (1:ℝ), ∀ {Q : FieldLaw 2} {D : ℝ} {μ : Crossing.Spectrum},
      Q ∈ clusterLaws ν S p → ∀ (d : Bond.Radial Q D μ) (L : ℝ),
      FiniteDimensional ℝ (Band (magneticExtension d.K) D L) ∧
      (Module.finrank ℝ (Band (magneticExtension d.K) D L) : ℝ) ≤
        Real.exp 1 * C^2 * (256:ℝ)^(2*L) := by
  obtain ⟨C,hC,hw⟩ := Wall.continuousEstimate Current.bounded_twist
  obtain ⟨_,hg⟩ := Equator.Rigid.Growth.of_twist hν Current.bounded_twist
  refine ⟨C,hC,?_⟩
  intro Q D μ hQ d L
  obtain ⟨_,h⟩ := (realizes_iff hν hS hp).mp hQ
  have hc := one_pos.trans_le hC
  have hs := hg.scales hν hS hp hQ d.homogeneous
  have hr := Dose.Sphere.Scale.determinant hν hS hp h hs (Bond.Stationary.axial_pos d)
    Current.bounded_twist hc hw
  have he : spin (magneticExtension d.K) = d.K :=
    funext fun m => funext (magneticExtension_spin d.K m)
  refine Volume.dimension_of_rate (Dose.Sphere.conformal d hν hS hp h)
    (Dose.Sphere.orbit d hν hS hp h) hc ?_ L
  rw [he]
  unfold Volume.AtRate at hr
  rw [endpoint d] at hr
  exact hr

theorem finite (hQ : Q ∈ clusterLaws ν S p) (d : Bond.Radial Q D μ) (L : ℝ) :
    FiniteDimensional ℝ (Band (magneticExtension d.K) D L) := by
  obtain ⟨_,_,h⟩ := count hν hS hp
  exact (h hQ d L).1

theorem compact (hQ : Q ∈ clusterLaws ν S p) (d : Bond.Radial Q D μ)
    {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    IsCompactOperator (flow (magneticExtension d.K) D t) := by
  obtain ⟨_,h⟩ := (realizes_iff hν hS hp).mp hQ
  exact Volume.flow_compact (Dose.Sphere.conformal d hν hS hp h)
    (Dose.Sphere.orbit d hν hS hp h) (finite hν hS hp hQ d) ht hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured
end
