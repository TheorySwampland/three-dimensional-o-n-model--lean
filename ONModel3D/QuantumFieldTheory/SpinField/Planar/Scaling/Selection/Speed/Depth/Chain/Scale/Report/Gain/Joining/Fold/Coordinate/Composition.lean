module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Slots
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Total
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two coefficient readings are linked through the desired
order, with an arbitrary common constant term and no symmetry
assumption on the multilinear outer coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate

open Finset PowerSeries WordJet
open FormalMultilinearSeries (compPartialSumTarget compPartialSumSource mem_compPartialSumTarget_iff
  mem_compPartialSumSource_iff compChangeOfVariables_sum compChangeOfVariables_length
  compChangeOfVariables_blocksFun)
open Marginal
open scoped Classical

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k j : ℕ}

theorem right (F : FormalMultilinearSeries ℝ X E) (R : FormalMultilinearSeries ℝ X X)
    (f : E →L[ℝ] ℝ) (x : X) (hj : j ≤ k) (t : ℝ) :
    coeff j ((collect k F R f x).2 t) =
      if j = 0 then 0 else f (F j (fun _ => curve k R x t)) := by
  rw [slots,FormalMultilinearSeries.compPartialSumSource,Finset.sum_sigma]
  have hz (m : ℕ) (h : j ≠ m) (u : Fin m → ℕ) :
      entry F R f x j t ⟨m,u⟩ = 0 := by simp only [entry,ite_eq_right h,mul_zero]
  by_cases he : j = 0
  · rw [ite_eq_left he]
    exact sum_eq_zero fun m hm => sum_eq_zero fun _ _ =>
      hz m (by have := mem_Ico.mp hm; omega) _
  rw [ite_eq_right he,sum_eq_single_of_mem j (mem_Ico.mpr ⟨Nat.pos_of_ne_zero he,
    Nat.lt_succ_of_le hj⟩)]
  · simp only [curve_eq,ContinuousMultilinearMap.map_sum_finset,map_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [entry,ite_eq_left rfl]
    rw [(F j).map_smul_univ (fun i => t^(u i)) (fun i => R (u i) (fun _ => x)),
      map_smul,smul_eq_mul,prod_pow_eq_pow_sum,mul_comm]
  intro m _ hm
  exact sum_eq_zero fun _ _ => hz m hm.symm _

theorem comp (F : FormalMultilinearSeries ℝ X E) (R : FormalMultilinearSeries ℝ X X)
    (f : E →L[ℝ] ℝ) (b : ℝ) (x : X) (k : ℕ) :
    Grade.linked k (read b f (F.comp R) x, fun t => read b f F (curve k R x t)) := by
  refine ⟨b • (1 : Grade.Pair) + collect k F R f x, (Grade.span k).add_mem
    ((Grade.span k).smul_mem b (Grade.one k)) (Coordinate.grade k F R f x),?_⟩
  intro j hj
  constructor
  · simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_one,map_add,map_smul,
      smul_eq_mul,coeff_one,left F R f x hj,read,coeff_mk]
    split <;> simp
  intro t
  simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_one,Pi.add_apply,Pi.smul_apply,Pi.one_apply,
    map_add,map_smul,smul_eq_mul,coeff_one,right F R f x hj,read,coeff_mk]
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate
end
