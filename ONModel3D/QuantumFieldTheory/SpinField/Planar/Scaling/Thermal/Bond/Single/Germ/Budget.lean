module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Sample

import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowCovariance

/-! The loss in the exterior magnetic reading is a power of its uncentered
coefficient mass. Its smooth test factor has an ordinary Riemann limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Infrared (Dipole)

theorem leg_mass (z : Spacing → Spacing) (a : Spacing) {g : RealTest} (hg : Collision.Window g) :
    ∑ x ∈ sites a g hg, legWeight z a g x = (z a).val * gridMass a g := by
  refine (hasSum_sum_of_ne_finset_zero ?_).unique ((gridMass_hasSum a g).mul_left (z a).val
    |>.congr_fun fun x => ?_)
  · intro x hx
    simp only [legWeight,not_ne_iff.mp (mt (mem_sites hg x).mpr hx),mul_zero]
  unfold legWeight
  ring

theorem budget_eq (z : Spacing → Spacing) (a : Spacing) {H : Dipole} (ha : H.Admissible) :
    budget z a ha = (z a).val^2 * (gridMass a H.1 * gridMass a H.2) := by
  rw [budget,supportPair,Finset.sum_product]
  simp only [price,← Finset.mul_sum,← Finset.sum_mul,leg_mass z a ha.1,leg_mass z a ha.2]
  ring

theorem budget_uniform {b : ℕ → Spacing} (hb : Vanishing b) {H : Dipole} (ha : H.Admissible) :
    ∃ C > (0:ℝ), ∀ (z : Spacing → Spacing) (i : ℕ),
      budget z (b i) ha ≤ C * (z (b i)).val^2 := by
  obtain ⟨C,hC⟩ := ((tendsto_gridMass hb H.1).mul (tendsto_gridMass hb H.2)).bddAbove_range
  refine ⟨|C|+1,by positivity,fun z i => ?_⟩
  rw [budget_eq,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self i)).trans
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
