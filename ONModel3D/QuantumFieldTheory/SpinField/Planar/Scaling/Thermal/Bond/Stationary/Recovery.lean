module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Lattice

/-! The Ward test, the three charge sectors and the two singlet probes
are evaluated on a single realization of the same magnetic law.
The resulting thermal direction applies to every realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open ConformalFieldTheory
open Crossing (Spectrum)
open Equator.Rigid (normalizedKernel)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {p : RealTest}
    {hS : IsRawField S} {u : ℕ → ℕ} {Δ k : ℝ} {A : Annulus}

theorem measured (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Uniqueness.Realizes ν S p u Q) (hs : Scales Q Δ)
    (hw : Lattice.Vanishes (fun i =>
      law ν S (probeUnit ν S p) (reciprocal (u i) (h.pos i))) p) :
    Conformal (Equator.Magnetic.kernel Q) Δ := by
  obtain ⟨_,_,hr,hk,ha⟩ := Equator.Magnetic.reconstructs hν hS hp h.cluster
  exact ((Lattice.vanishes_iff hν hS hp h.cluster hs h.limit).mp hw).conformal hr hk ha hs

structure Observation (ν : State) {S : LatticeFamily} (hS : IsRawField S) (p : RealTest)
    (Q : FieldLaw 2) (u : ℕ → ℕ) (A : Annulus) (Δ k : ℝ) : Prop where
  magnetic : Uniqueness.Realizes ν S p u Q
  shape : Single.Shape A Q Δ k
  translated : Single.Calibrated A Q k
  wall : Single.Integer A ν hS p Q
  ward : Lattice.Vanishes (fun i =>
    law ν S (probeUnit ν S p) (reciprocal (u i) (magnetic.pos i))) p
  sector : Tests u magnetic.pos 0
  signal : Detects u magnetic.pos k

theorem Observation.read (h : Observation ν hS p Q u A Δ k)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (ht : Current.BoundedTwist) :
    ∃ (μ : Spectrum) (d : Radial Q Δ μ), d.K = normalizedKernel Q ∧
      A.Selects ν hS p Q (Single.overlap A Q) ∧ Annulus.Measures (Single.overlap A Q) μ := by
  have hc := measured hν hS hp h.magnetic h.shape.scales h.ward
  obtain ⟨μ,d,hd,_⟩ := radial hν hS hp ht h.magnetic h.shape.scales hc h.sector
  obtain ⟨_,hg⟩ := Equator.Rigid.Growth.of_twist hν ht
  have hu := hg.unit hν hS hp h.magnetic.cluster
  have hdip := (detects_iff hν hS hp h.magnetic hu h.shape.scales d hd).mp h.signal
  exact ⟨μ,d,hd,h.wall.measures hν hp h.magnetic.cluster h.shape h.translated d hdip⟩

/-- The thermal line may be chosen separately at each cluster law. -/
def Observed (ν : State) {S : LatticeFamily} (hS : IsRawField S) (p : RealTest) : Prop :=
  ∀ Q ∈ clusterLaws ν S p, ∃ u A Δ k, Observation ν hS p Q u A Δ k

theorem Observed.source (h : Observed ν hS p)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (ht : Current.BoundedTwist) :
    AnnularSource ν hS p := by
  intro Q hQ
  obtain ⟨u,A,Δ,_,ho⟩ := h Q hQ
  obtain ⟨μ,d,_,hs,hm⟩ := ho.read hν hp ht
  exact ⟨A,_,Δ,μ,⟨d⟩,hs,hm⟩

theorem Observed.recovers (h : Observed ν hS p)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (ht : Current.BoundedTwist) :
    Recovers ν hS p :=
  (h.source hν hp ht).recovers hν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary
end
