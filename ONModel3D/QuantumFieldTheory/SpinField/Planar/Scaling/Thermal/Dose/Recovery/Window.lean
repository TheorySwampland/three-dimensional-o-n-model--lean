module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Candidate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Cosine

/-! Only the annular lattice comparison remains in the
critical bond trial after fixing the measured Ward tests.
The dyadic overlap uses the exponent of the magnetic dipole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Uniqueness (Realizes)
open Mirror (Image Packet)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {Q : FieldLaw 2} {Δ d e : ℝ}

open Equator.Rigid (Measured)
open Equator.Law (dimension)
open Bond.Stationary (Trial)

def Window (h : Realizes ν S p u Q) (hS : IsRawField S) : Prop :=
  ∃ T : Bond.Single.Template,
    Bond.Single.Reading h hS T (dimension p Q) ((1/2:ℝ)^candidate p Q) ∧
    Bond.Single.Integer (T.annulus (dimension p Q)) ν hS p Q

def Annular (ν : Collision.State) {S : LatticeFamily} (hS : IsRawField S) (p : RealTest) : Prop :=
  ∀ Q ∈ clusterLaws ν S p, ∃ u, ∃ h : Realizes ν S p u Q, Window h hS

variable (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hw : Measured ν S p)
include hν hp hw

theorem window_iff (h : Realizes ν S p u Q) : Window h hS ↔ Trial h hS := by
  rw [trial_iff hν hS hp h hw,ratio_eq hν hS hp hw h,and_iff_right (sector hν hS hp h hw)]
  rfl

theorem Annular.recovers (ha : Annular ν hS p) : Bond.Recovers ν hS p := by
  refine recovery hν hp hw ?_
  intro Q hQ
  obtain ⟨u,h,ht⟩ := ha Q hQ
  exact ⟨u,h,(window_iff hν hp hw h).mp ht⟩

theorem Annular.joint (ha : Annular ν hS p) (hr : Cosine ν S p) :
    Bond.Recovers ν hS p ∧ ∃ k C, 0 < C ∧ Transport.Flow ν k C := by
  have hb := ha.recovers hν hp hw
  exact ⟨hb,hr.transport hν hp hb⟩

theorem Annular.energy (ha : Annular ν hS p) (hQ : Q ∈ clusterLaws ν S p) :
    candidate p Q = Bond.energy Q :=
  energy_eq hν hS hp hw hQ ((ha.recovers hν hp hw).exponents hν hp hQ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
