module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Product

/-! A tested product for a single side and its remaining holes gives
both columns needed for the physical readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (physical read_inner tested_product identify)
open Hole.Layer (Region patch joint localOp separated column both joint_insert)
open scoped ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ι : Type} [DecidableEq ι]
    (Y Z : ι → Region) {j : ι} {S : Finset ι}

theorem commute (hj : j ∉ S) (p : Light.Index) :
    Commute ((localOp Y Z j).val p) ((joint Y Z S).val p) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Hole.Layer.joint_empty]
    exact Commute.one_right _
  | @insert k S hk ih =>
    have h : j ≠ k ∧ j ∉ S := by simpa only [mem_insert,not_or] using hj
    have hk' : k ∉ insert j S := by simp [Ne.symm h.1,hk]
    change _ * _ = _ * _
    rw [← joint_insert Y Z hj, Finset.insert_comm, joint_insert Y Z hk', joint_insert Y Z h.2,
      (ih h.2).eq, joint_insert Y Z hk, mul_assoc]

variable [Finite ι] {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop)

theorem tested_columns (hj : j ∉ S)
    (hd : ∀ᶠ i in U, separated Y Z i)
    (hf : Light.Plane.Framed V t (patch (Y j) (Z j))) {s : ℝ} (hs : 0 < s)
    (h : Light.Plane.Tested hν hv ht s (localOp Y Z j) (joint Y Z S))
    (η : physical hν hv ht) :
    both hν hv ht Y Z η j S := by
  have hc : ∀ y : physical hν hv ht, column hν hv ht Y Z j S y := by
    intro y x
    rw [read_inner,Light.Ultra.operator_mul V (.of_forall (joint_insert Y Z hj))]
    exact (tested_product hν hv ht hs (.of_forall (commute Y Z hj)) h hf
      (Hole.Layer.localOp_on Y Z hv hd j)
      ((identify hν hv ht).symm x) ((identify hν hv ht).symm y)).1
  exact ⟨hc _,hc _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
