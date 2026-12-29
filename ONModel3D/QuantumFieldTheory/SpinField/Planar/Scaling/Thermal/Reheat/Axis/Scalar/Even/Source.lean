module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Group
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Regular

/-! Both group comparisons are valid on each free thermal row.
Sampling positive windows and taking the joint moment limit gives
the unitarity word source in the original field units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Critical Collision NonGaussian
open FirstZero (Label)
open Collision.Group.Word (Bound)
open Collision.Removal (sample sample_all sample_value)
open Crossing.Unitarity.Word (Source)
open Length.Return (Active)

variable {S : LatticeFamily} {Q : FieldLaw 2}

private theorem windows (p : List Label) : Windows (p.map Subtype.val) := by
  intro f hf
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
  exact u.property

private theorem lattice {ν : State} (hν : Active ν) (hS : IsRawField S)
    (z : UnitFn) (d : Spacing) : Source (law ν S z d) where
  regular := Length.Newton.Reconstruction.law_regular hν hS z d
  group p n a b he := by
    have hg := hν.positive_group (sample_all hS z d (windows p)) (sample_all hS z d (windows n))
      (sample_all hS z d (windows a)) (sample_all hS z d (windows b))
      (by simpa only [List.length_map] using he)
    have h := Bound.pull (sample hS z d) hg
    have hw : Bound (moment (law ν S z d))
        (p.map Subtype.val) (n.map Subtype.val) (a.map Subtype.val) (b.map Subtype.val) := by
      simpa only [sample_value] using h
    exact Bound.pull Subtype.val hw

theorem source (hS : IsRawField S) (hQ : Q ∈ family S) : Source Q := by
  obtain ⟨b,a,z,h⟩ := hQ
  exact Source.of_limit (fun i => lattice (Active.band (b i)) hS (fun _ => z i) (a i)) h.field

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
