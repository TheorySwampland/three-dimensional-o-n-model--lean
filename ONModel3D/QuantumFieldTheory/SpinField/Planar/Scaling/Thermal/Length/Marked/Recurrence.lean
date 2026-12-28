module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Recurrence.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Recurrence.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Shift

/-! The two physical return windows use just the times at which the
shifted tail is marked. Both are attached to one and the same
realization of the central normalized law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (Cycle)
open Return (Schedule Family Path Snapshot normalized ReturnsWith middle)
open IntegerCharge.Growth.Return (Visits Reads)
open Reheat (profile)

variable {D c : ℝ} {s : Schedule D} {E : Set ℕ} {F : Tail → FieldLaw 2} {q : Cycle}

theorem return_windows (hF : Family s F) (hE : E ⊆ middle) (hc : 0 < c)
    (hd : Axis s E c) (he : Visits E q)
    (ht : ∀ i, Reads q (Return.Recurrence.test F i))
    {ν : Path} {S : LatticeFamily} {z : UnitFn} {U : Tail}
    (hμ : Snapshot ν S z (normalized (F q.main)) U) :
    let P := F q.main
    let g := fun u => (profile P 1)⁻¹ * profile P u
    ReturnsWith U ν z (normalized P) g (q.radial : Filter ℝ) ∧
      ReturnsWith U ν z (normalized P) g q.far := by
  have h₁ := hc.trans_le (profile_one hF hd he.centre)
  constructor
  · rw [Cycle.radial, Ultrafilter.coe_map]
    exact returns_map_on (V := q.down) hμ h₁ (fun i => (ht i).inward)
      NonGaussian.Harmonic.Spatial.unit_pos
      (he.inward.mono fun d hu => down hF hE hc hd (q := q) he.centre d hu)
  · exact returns_map_on (V := q.up) (r := fun n => (2:ℝ)^n)
      hμ h₁ (fun i => (ht i).outward) (pow_pos zero_lt_two)
      (he.outward.mono fun d hu => up hF hE hc hd (q := q) he.centre d hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
