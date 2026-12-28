module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Rank
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Joint critical recovery using the prescribed cosine
probes. The image is needed only for a null packet paired
with the original reference bond. -/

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

def Cosine (ν : Collision.State) (S : LatticeFamily) (p : RealTest) : Prop :=
  Recorded ν S p Neutral.Fourier.Reads

theorem Cosine.transport (ha : Cosine ν S p)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Transport.Flow ν k C :=
  of_eliminates (Recorded.eliminates (R := Neutral.Fourier.Reads) ha hν hp hb
    (fun ht h hd => ht.rank hν hp hb Current.bounded_twist h hd)) hν hp hb

theorem cosine (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p)
    (ha : ∀ Q ∈ clusterLaws ν S p, ∃ u, ∃ h : Realizes ν S p u Q, Trial h hS)
    (hr : Cosine ν S p) :
    Bond.Recovers ν hS p ∧ ∃ k C, 0 < C ∧ Transport.Flow ν k C := by
  have hb := recovery hν hp hw ha
  exact ⟨hb,hr.transport hν hp hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
