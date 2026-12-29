module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Cube

/-! Observable digits of a finite plane layer, and the deterministic extension outside it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Weight

open Filter MeasureTheory Set Real
open scoped Topology
open StatisticalMechanics PhaseDiagram
open Stiffness.Decouple
open scoped InnerProductSpace
open Angle (turn step step_pos)
open UniqueCFT.Entropy
open NonGaussian (betaChi)

variable {n : ℕ} {x : Sweep.Site}

theorem member : place x ∈ box n ↔ x ∈ layer n := by
  simp only [box,layer,Fintype.mem_piFinset,Finset.mem_Icc]
  constructor
  · intro h j
    fin_cases j
    · exact h 1
    exact h 2
  intro h j
  fin_cases j
  · change -(n:ℤ) ≤ 0 ∧ 0 ≤ (n:ℤ)
    omega
  · exact h 0
  exact h 1

theorem outside (n : ℕ) : ∀ᵐ z ∂(data (sample n)).toMeasure,
    ∀ i : Bit, i.1 ∉ layer n → z i = word XY.aligned i := by
  rw [data,sample,XY.freeLaw,volumeLaw,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map]
  apply ae_all_iff.mpr
  intro i
  by_cases hi : i.1 ∈ layer n
  · exact .of_forall fun _ h => (h hi).elim
  simp only [hi,not_false_eq_true,true_implies]
  have h : MeasurableSet {z : Bit → Bool | z i = word XY.aligned i} :=
    (measurable_pi_apply i) (measurableSet_singleton _)
  rw [ae_map_iff measurable_word.aemeasurable h,
    ae_map_iff (p := fun σ => word σ i = word XY.aligned i)
      (continuous_fill (box n) XY.aligned).measurable.aemeasurable (measurable_word h)]
  exact .of_forall fun η => by rw [word,fillRegion,dite_eq_right (mt member.mp hi),word]

theorem sample_pair (n : ℕ) (i : Bit) (hi : i.1 ∈ layer n) :
    Bit.Pair (data (sample n)) i (price betaChi i.2) :=
  (cube betaChi (member.mpr hi)).pair

theorem free_pair {ν : State} {β : ℝ} (hν : IsFreeBoundaryState β ν) (i : Bit) :
    Bit.Pair (data ν) i (price β i.2) :=
  (infinite hν _).pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Weight
end
