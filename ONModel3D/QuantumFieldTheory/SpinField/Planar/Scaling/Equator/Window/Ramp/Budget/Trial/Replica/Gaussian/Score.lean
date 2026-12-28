module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! A single Gaussian likelihood has integral one. Restriction to the
finite set of active tags gives the same statement for the full sheet,
without any countability assumption on the available precisions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Stress.Fixed.Construction.Displacement.Report

private theorem score_unit (v : Channel.Vector) :
    (∫ z, Real.exp (White.score v z) ∂Heat.noise (Fin 2)) = 1 := by
  have hm : Measurable (fun z => Real.exp (White.score v z)) := by
    unfold White.score
    fun_prop
  have he : (∫⁻ z, ENNReal.ofReal (Real.exp (White.score v z)) ∂Heat.noise (Fin 2)) = 1 := by
    simpa using (White.tilt v (fun _ => 1) measurable_const).symm
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    hm.aestronglyMeasurable, he, ENNReal.toReal_one]

theorem score_noise (D : Finset White.Tag) (v : White.Tag → Channel.Vector) :
    (∫ z, Real.exp (∑ j ∈ D, White.score (v j) (z j)) ∂White.noise) = 1 := by
  let r := fun z : White.Tag → Channel.Vector => fun j : ↥D => z j.val
  have hr : MeasurePreserving r White.noise (Measure.pi fun _ : ↥D => Heat.noise (Fin 2)) :=
    ⟨Measurable.of_eval fun j => measurable_pi_apply j.val,
      Measure.infinitePi_map_restrict (fun _ : White.Tag => Heat.noise (Fin 2))⟩
  let f := fun z : ↥D → Channel.Vector => ∏ j, Real.exp (White.score (v j.val) (z j))
  have hf : Measurable f := by
    unfold f White.score
    fun_prop
  calc
    _ = ∫ z, f (r z) ∂White.noise := by
      refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only
      rw [Real.exp_sum, ← prod_attach]
      rfl
    _ = ∫ z, f z ∂White.noise.map r :=
      (integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = 1 := by
      unfold f
      rw [hr.map_eq, integral_fintype_prod_eq_prod (E := fun _ : ↥D => Channel.Vector)
        (fun j z => Real.exp (White.score (v j.val) z))]
      simp only [score_unit, prod_const_one]

theorem score_sum {k : ℕ} (v : Fin k → Channel.Vector) (z : Channel.Vector) :
    (∑ i, White.score (v i) z) =
      (∑ l : Fin 2, (((∑ i, v i l) ^ 2 - ∑ i, v i l ^ 2) / 2)) +
        White.score (∑ i, v i) z := by
  unfold White.score
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [Finset.sum_apply, sum_sub_distrib, ← sum_mul, ← sum_div]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
