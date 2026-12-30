module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.GateMap

/-! Read a partition of finite digits on the wall square, with the
lattice coordinates turned into the usual time-zero coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Gate

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit place word)
open Equator.Plane.Bridge (in_area Row hit)
open Stiffness.Markov (reindex)
open Selection.Network.Eliminate.Origin.Outside (turn)
open Thermal.Exclusion.Detection.Positive (square)
open Positive.Rank (coord Patch)
open Positive.Disk.Split (Mask separate)
open Positive.Disk.Gibbs (Bin)
open Positive.Cross.Plane (State embed)
open Planar.Recovery.Plane.Hole (Reading)
open UniqueCFT.Entropy (readPattern)
open Angle (Within exchange)
open scoped Classical

variable {h : ℕ} {S : Mask h} {I : Type}

def record (w : Positive.Config (Patch h)) (k : Bit) : Bool :=
  if hv : exchange (place k.1) ∈ square h then Equator.Plane.digit k.2 (w ⟨_,hv⟩) else false

theorem record_cell {s : Finset Bit} (hs : Within h s) (x : Row s)
    (w : Positive.Config (Patch h)) :
    readPattern s (record w) = x ↔ w ∈ Angle.cell hs x := by
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  change record w k.val = x k ↔ _
  rw [record,dite_eq_left (hs _ (in_area k))]
  rfl

theorem record_turn {s : Finset Bit} (hs : Within h s) (σ : SpinConfiguration 2) :
    readPattern s (word σ) = readPattern s (record (coord h (reindex (turn 0) σ))) :=
  (Angle.mem_cell hs _ σ).mpr ((record_cell hs _ _).mp rfl)

theorem bin [DecidableEq I] (S : Mask h) {u : I → Reading}
    (hp : Vacuum.Partition u) (hw : ∀ j, Within h (u j).s) :
    ∃ b : Bin S I, ∀ j σ,
      (u j).value σ = if reindex (turn 0) σ ∈ b.event j then 1 else 0 := by
  choose f hf using fun w : Positive.Config (Patch h) => hp (record w)
  have hm (j : I) : MeasurableSet {w | f w = j} := by
    let A := {x : Row (u j).s // (u j).f x = 1}
    have he : {w | f w = j} = ⋃ x : A, Angle.cell (hw j) x.val := by
      ext w
      rw [Set.mem_iUnion,Set.mem_ofPred_eq]
      constructor
      · intro hj
        refine ⟨⟨readPattern _ (record w),(hf w j).trans (ite_eq_left hj)⟩,?_⟩
        exact (record_cell (hw j) _ _).mp rfl
      rintro ⟨x,hx⟩
      have hh := hf w j
      rw [(record_cell (hw j) _ _).mpr hx,x.property] at hh
      by_contra hne
      exact one_ne_zero (hh.trans (ite_eq_right hne))
    rw [he]
    exact MeasurableSet.iUnion fun _ => Angle.cell_measurable _ _
  let b : Bin S I := ⟨fun p => f ((separate S).symm p),
    fun j => (hm j).preimage (separate S).symm.continuous.measurable⟩
  refine ⟨b,fun j σ => ?_⟩
  rw [Reading.value,record_turn (hw j),hf]
  refine if_congr ?_ rfl rfl
  change _ ↔ f ((separate S).symm ((separate S) (coord h (reindex (turn 0) σ)))) = j
  rw [Homeomorph.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Gate
end
