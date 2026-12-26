module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Calibration
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Family
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice

/-! A failed power bound produces a family of fields. The centre and
the two returns can be chosen after prescribing additional countably
many observables. At this centre the second collision coefficient is
strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Critical NonGaussian Filter Scaling
open Scaling.Collision (UnitFn)
open Scaling.FirstZero.Orbit (Cycle reading Snapshot unitReading ReturnsWith)
open Scaling.FirstZero.Return (Tail)
open History (State)

structure Family (ν : State) where
  S : LatticeFamily
  z : UnitFn
  E : Set ℕ
  η : ℝ
  F : Tail → FieldLaw 2
  calibrate : Calibrated ν z E
  records : Length.Rich ν η E
  sample : ∀ U, Snapshot ν S z (F U) U
  strict : ∀ U, E ∈ U.val → Strict (F U)

variable {ν : State}

theorem exists_family (hν : IsFreeBoundaryState betaChi ν) (h : ¬ PowerBound ν) :
    Nonempty (Family ν) := by
  obtain ⟨η,E,hr⟩ := Length.rich hν h
  obtain ⟨z,hz⟩ := exists_calibrated hν hr
  let S : LatticeFamily := latticeField fun _ => ⟨1,zero_lt_one⟩
  have hs : IsRawField S := isLatticeField _
  obtain ⟨F,hF,hstrict⟩ := family hz hr hs
  exact ⟨⟨S,z,E,η,F,hz,hr,hF,hstrict⟩⟩

structure Recurrent (A : Family ν) (q : Cycle) : Prop extends Orbit A.E A.F q where
  first : unitReading (A.F q.main) 1 = 1
  second : 0 < unitReading (A.F q.main) 2
  strict : Strict (A.F q.main)
  inner : ReturnsWith q.main ν A.z (A.F q.main) (radial (A.F q.main)) (q.radial : Filter ℝ)
  outer : ReturnsWith q.main ν A.z (A.F q.main) (radial (A.F q.main)) q.far

theorem Family.recurrent (A : Family ν) {ι : Type} [Countable ι] (D : ι → Tail → ℝ)
    (hD : ∀ k, @Measurable Tail ℝ (borel Tail) _ (D k)) :
    ∃ q, Recurrent A q ∧ ∀ k, Return.Reads q (D k) := by
  obtain ⟨q,ho,hd⟩ := orbit A.sample A.records.dense D hD
  exact ⟨q,⟨ho,one A.calibrate (A.sample q.main) ho.visits.centre,
    positive A.calibrate A.records ho.visits (A.sample q.main), A.strict q.main ho.visits.centre,
    ho.inner A.calibrate A.sample,ho.outer A.calibrate A.sample⟩,hd⟩

theorem Family.exists_recurrent (A : Family ν) : ∃ q, Recurrent A q := by
  obtain ⟨q,hq,_⟩ := A.recurrent (ι := Unit) (fun _ _ => 0)
    (fun _ => (show Continuous (fun _ : Tail => (0:ℝ)) from continuous_const).borel_measurable)
  exact ⟨q,hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample
end
