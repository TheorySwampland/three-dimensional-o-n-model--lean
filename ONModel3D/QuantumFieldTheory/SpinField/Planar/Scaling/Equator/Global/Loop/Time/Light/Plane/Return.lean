module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Refine

/-! # Forward and reverse errors on fixed cylinder events -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}
open scoped Classical

variable {p : Index} {s : Finset Bit}

set_option maxHeartbeats 480000 in
theorem atom_error (hs : s ⊆ selected ν p) (x : Row s) :
    ‖restrict ν p (atom ν x) - sampleAtom p x‖ ≤ 1 / ((depth ν p:ℝ)+1) := by
  have he := align_event (H := Whole ν) (E := Wave.Layer p) (J := Row (selected ν p))
    (u := fun z => atom ν z) (fun z => sampleAtom p z)
    (fun _ _ h => atom_orthogonal ν h) (fun z => Wave.restrictBits hs z = x)
  have h := he.trans (cost_norm ν p)
  rw [← atom_refine ν hs x,← sampleAtom_refine p hs (selected_subset ν p) x] at h
  exact h

theorem atom_back (hs : s ⊆ selected ν p) (x : Row s) :
    ‖(restrict ν p).adjoint (sampleAtom p x) - atom ν x‖ ≤
      1 / ((depth ν p:ℝ)+1) := by
  rw [restrict_adjoint,atom_refine ν hs x,sampleAtom_refine p hs (selected_subset ν p) x]
  refine (align_event (fun z : Row (selected ν p) => atom ν z)
    (u := fun z => sampleAtom p z)
    (fun _ _ h => sampleAtom_orthogonal p (selected_subset ν p) h)
    (fun z => Wave.restrictBits hs z = x)).trans ?_
  refine le_trans (le_of_eq ?_) (cost_norm ν p)
  exact Finset.sum_congr rfl fun z _ => abs_sub_comm _ _

theorem back_bound (ν : ProbabilityMeasure Config) (p : Index) :
    ‖(restrict ν p).adjoint‖ ≤ 1 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact restrict_bound _ _

theorem atom_return (hs : s ⊆ selected ν p) (x : Row s) :
    ‖(restrict ν p).adjoint (restrict ν p (atom ν x)) - atom ν x‖ ≤
      1 / ((depth ν p:ℝ)+1) + 1 / ((depth ν p:ℝ)+1) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
      ((restrict ν p).adjoint (sampleAtom p x)) _).trans (add_le_add ?_ (atom_back hs x))
  rw [← map_sub]
  exact (((restrict ν p).adjoint.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (back_bound _ _))).trans (atom_error hs x)

theorem atom_return_limit (hν : IsFreeBoundaryState betaChi ν) (l : Filter ℕ) (x : Row s) :
    Tendsto (fun p => (restrict ν p).adjoint (restrict ν p (atom ν x))) (mesh l)
      (𝓝 (atom ν x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he := (allowance_limit hν l).add (allowance_limit hν l)
  rw [add_zero] at he
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (((selected_limit hν l).eventually (eventually_ge_atTop s)).mono fun _ hs =>
      atom_return hs x) he

theorem atom_limit (hν : IsFreeBoundaryState betaChi ν) (l : Filter ℕ) (x : Row s) :
    Tendsto (fun p => ‖restrict ν p (atom ν x)-sampleAtom p x‖) (mesh l) (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (((selected_limit hν l).eventually (eventually_ge_atTop s)).mono fun _ hs =>
      atom_error hs x) (allowance_limit hν l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
