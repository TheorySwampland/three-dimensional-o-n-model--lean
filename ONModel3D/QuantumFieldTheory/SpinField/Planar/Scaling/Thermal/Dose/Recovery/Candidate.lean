module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Exponent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The candidate energy and the measured dyadic ratio
belong to one normalized magnetic law. Both are independent
of the integer realization used to read the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Uniqueness (Realizes)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {u v : ℕ → ℕ} {Q : FieldLaw 2} {Δ d e : ℝ}

open Bond.Stationary (Tests Detects signal signal_limit detects_iff)
open Equator.Rigid (line normalizedKernel)
open Neutral.Dipole (Profile amplitude)
open Stress Stress.Insertion.Radial
open Crossing (Spectrum)
open Leg (Geometry Magnetic)

open Equator.Rigid (Measured)
open Equator.Law (dimension)
open Neutral.Dipole (exponent)

def candidate (p : RealTest) (Q : FieldLaw 2) : ℝ :=
  exponent (normalizedKernel Q) (dimension p Q)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p)
include hν hS hp hw

theorem spectral (hQ : Q ∈ clusterLaws ν S p) :
    let D := dimension p Q
    let e := candidate p Q
    ∃ (μ : Spectrum) (r : Bond.Radial Q D μ), r.K = normalizedKernel Q ∧
      (∃ y, Profile r.K D e y) ∧ 2*D ≤ e ∧ e + 1/1000 < min (4*D) (11/4) := by
  obtain ⟨u,h⟩ := (Uniqueness.realizes_iff hν hS hp).mp hQ
  obtain ⟨_,hs,hc⟩ := hw.primary hν hS hp hQ
  obtain ⟨μ,r,hr,_⟩ := Bond.Stationary.radial hν hS hp Current.bounded_twist h hs hc
    (sector hν hS hp h hw)
  obtain ⟨hg,hf,_⟩ := Sphere.Scale.critical hν hS hp h hs hc
  rw [← hr] at hg hf
  have hb := Bond.cluster_wick hν hS hp hQ
  obtain ⟨d,y,hy⟩ := Neutral.Dipole.profile r hg hb hf
  have he : candidate p Q = d := by rw [candidate,← hr,hy.exponent hg]
  dsimp only
  rw [he]
  exact ⟨μ,r,hr,⟨y,hy⟩,hy.interval r hg hb⟩

theorem ratio_eq (h : Realizes ν S p u Q) :
    ratio u h.pos = (1/2:ℝ) ^ candidate p Q := by
  obtain ⟨_,hs,hc⟩ := hw.primary hν hS hp h.cluster
  obtain ⟨d,⟨_,hy⟩,hl,_⟩ := intrinsic hν hS hp h hs hc (sector hν hS hp h hw)
  rw [candidate,hy.exponent (Sphere.Scale.geometry hν hS hp h hs hc)]
  exact hl.limUnder_eq

theorem detects (h : Realizes ν S p u Q) (k : ℝ) :
    Detects u h.pos k ↔ k = (1/2:ℝ) ^ candidate p Q := by
  rw [← ratio_eq hν hS hp hw h]
  have hh := detection hν hS hp h hw
  exact ⟨hh.2.2 k,fun he => he.symm ▸ hh.2.1⟩

theorem energy_eq (hQ : Q ∈ clusterLaws ν S p) (hd : Bond.Detected Q (dimension p Q) e) :
    candidate p Q = e := by
  obtain ⟨u,h⟩ := (Uniqueness.realizes_iff hν hS hp).mp hQ
  obtain ⟨L,μ,⟨r₀⟩,hl,hu,hv⟩ := hd
  obtain ⟨r,hr⟩ := Bond.Stationary.canonical r₀ hν hS hp hQ
  have hs := (hw.primary hν hS hp hQ).2.1
  have he := (detects_iff hν hS hp h (Bond.Stationary.axial_pos r) hs r hr).mpr
    (Bond.Singlet.test r (Bond.cluster_wick hν hS hp hQ) hl hu hv)
  exact (Real.strictAnti_rpow_of_base_lt_one
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)).injective
      ((detects hν hS hp hw h _).mp he).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
