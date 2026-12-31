module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Candidate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Primary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The leading visible singlet for one primary subsequential law of
the free state at the susceptibility threshold. No property of the
other subsequential laws is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction NonGaussian Planar.Scaling
open Planar.Scaling.Thermal
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)
open Dose.Neutral.Dipole (amplitude)
open Dose.Recovery (candidate response)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ primaryLaws ν S p)
include hν hS hp hQ

/-- The probe fixes both the magnetic dimension and the energy of
the dipole profile. All integer meshes realizing this law give the
same positive coefficient at every fixed outer radius. -/
theorem spectral :
    let D := dimension p Q
    let e := candidate p Q
    ∃ (μ : Crossing.Spectrum) (r : Bond.Radial Q D μ), r.K = normalizedKernel Q ∧
      Dose.Leg.Geometry r.K D ∧
      ∃! y, Visible r e y ∧
        ∀ {u}, ∀ h : Uniqueness.Realizes ν S p u Q, ∀ s : ℝ, 0 < s → s ≤ 1 →
          Tendsto (response u h.pos s) (𝓝[>] 0) (𝓝 (amplitude r.K D e y * s^e)) := by
  obtain ⟨_,h⟩ := (Uniqueness.realizes_iff hν hS hp).mp hQ.1
  obtain ⟨hs,hc⟩ := Equator.Rigid.Special.Radial.primary_dimension hν hS hp hQ
  have ht := Dose.Recovery.standard hν hS hp h hs hc le_rfl
  obtain ⟨μ,r,hr,_⟩ := Bond.Stationary.radial hν hS hp Planar.Current.bounded_twist h hs hc ht
  obtain ⟨hg,hf,_⟩ := Dose.Sphere.Scale.critical hν hS hp h hs hc
  rw [← hr] at hg hf
  have hv := spectral_of_radial r hg (Bond.cluster_wick hν hS hp hQ.1) hf
  have he : candidate p Q = Dose.Neutral.Dipole.exponent r.K (dimension p Q) := by
    rw [candidate,hr]
  rw [← he] at hv
  obtain ⟨y,hy,hu⟩ := hv
  exact ⟨μ,r,hr,hg,y,⟨hy,fun {_} h' _ hh hh' =>
    Dose.Recovery.response_limit hν hS hp h' hs r hr hg hy.profile hh hh'⟩,fun z hz =>
      hu z hz.1⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary
end
