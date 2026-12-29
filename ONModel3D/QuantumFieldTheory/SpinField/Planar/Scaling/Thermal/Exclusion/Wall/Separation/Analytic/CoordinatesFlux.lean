module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Fresh

/-! The field at a physical grid point is exactly the field in
the transported angular table. The equality holds before taking
the lattice limit, including all orderings of the stress slots. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter MeasureTheory QFTInfra.Foundation
open Delete.Exterior.Shell (area measurable_region)
open Delete.Exterior.Packing (addOne)
open Stress.Fixed.Construction (boxWord)

variable {ι : Type*} {s : Marks}

theorem move_first (Z : Experiment ι) (s : Marks) (t : ℝ)
    (j : Fin 3) (y : Point 2) (i : ι) :
    Z.read ((y,j)::s) t i =
      value (Z.W i) (Z.inlet s t (travel Z.origin Z.unit t y) i) (Z.fresh s j i) := by
  unfold read value
  apply integral_congr_ae
  refine .of_forall fun σ => ?_
  simp only [boxWord,inlet,fresh,centers,letters,positions,probes,Parallel.join,
    List.length_cons,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    List.get_cons_zero,show ∀ k : Fin s.length, ((y,j)::s).get k.succ = s.get k from fun _ => rfl]
  ring

theorem field_entry (Z : Experiment ι) (U : Ultrafilter ι) (hs : Within shell s)
    (t : ℝ) (j : Fin 3) {y : Point 2} (hy : y ∈ shell) :
    table U shell Z.read ((y,j)::s) t =
      Z.field U s t j (travel Z.origin Z.unit t y) := by
  rw [table,ite_eq_left (hs.push hy j),field]
  congr 1
  exact funext (move_first Z s t j y)

theorem flux_full (Z : Experiment ι) (U : Ultrafilter ι) (hs : Within shell s)
    (t : ℝ) :
    Z.flux U s t = ∫ y, ∑ j, transport (matrix Z.unit⁻¹) (test Z.unit⁻¹) s t y j *
      Z.field U s t j (travel Z.origin Z.unit t y) := by
  rw [flux,area]
  refine Eq.trans (b := ∫ y in shell, ∑ j,
    transport (matrix Z.unit⁻¹) (test Z.unit⁻¹) s t y j *
      Z.field U s t j (travel Z.origin Z.unit t y)) ?_ ?_
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurable_region] with y hy
    simp only [addOne,smul_eq_mul,field_entry Z U hs t _ hy]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  simp only [Parallel.outside hy,zero_mul,Finset.sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
