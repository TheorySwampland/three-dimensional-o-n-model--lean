module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Critical lattice recovery using the established cylinder
bound. It applies before any choice of a heated endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Uniqueness (Realizes)
open Mirror (Image Packet)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {Q : FieldLaw 2} {Δ d e : ℝ}

open Bond.Stationary (Trial)

variable (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p)
    (ha : ∀ Q ∈ clusterLaws ν S p, ∃ u, ∃ h : Realizes ν S p u Q, Trial h hS)
include hν hp hw ha

theorem recovery : Bond.Recovers ν hS p :=
  (Bond.Stationary.observed hν hp hw ha).recovers hν hp Current.bounded_twist

theorem critical (hb : Plane ν S p (fun e d => d ≤ e)) :
    Bond.Recovers ν hS p ∧ ∃ k C, 0 < C ∧ Transport.Flow ν k C :=
  joint hν hp hw Current.bounded_twist ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
