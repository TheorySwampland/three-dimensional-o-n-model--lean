module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a prescribed positive total degree every composition of it
is retained. Coefficient zero comes only from the base reading. -/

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

theorem left (F : FormalMultilinearSeries ℝ X E) (R : FormalMultilinearSeries ℝ X X)
    (f : E →L[ℝ] ℝ) (x : X) (hj : j ≤ k) :
    coeff j (collect k F R f x).1 =
      if j = 0 then 0 else f (F.comp R j (fun _ => x)) := by
  simp only [collect,Prod.fst_sum,Prod.smul_fst,Grade.basis,map_sum,map_smul,
    smul_eq_mul,coeff_X_pow]
  by_cases hz : j = 0
  · subst j
    rw [ite_eq_left rfl]
    refine sum_eq_zero fun u hu => ?_
    have hl : 1 ≤ u.2.length := (mem_compPartialSumTarget_iff.mp hu).1
    have hh := hl.trans u.2.length_le
    rw [ite_eq_right (by omega),mul_zero]
  rw [ite_eq_right hz]
  let T : Finset Block := Finset.sigma ({j} : Finset ℕ) fun _ => univ
  have ht : T ⊆ indices k := by
    rintro ⟨n,c⟩ hu
    have hn : n = j := mem_singleton.mp (mem_sigma.mp hu).1
    subst n
    exact mem_compPartialSumTarget_iff.mpr
      ⟨c.length_pos_iff.mpr (Nat.pos_of_ne_zero hz),
        Nat.lt_succ_of_le (c.length_le.trans hj),
        fun i => Nat.lt_succ_of_le ((c.blocksFun_le i).trans hj)⟩
  rw [← Finset.sum_subset ht]
  · rw [show T = Finset.sigma ({j} : Finset ℕ) (fun _ => univ) from rfl,
      Finset.sum_sigma,Finset.sum_singleton]
    simp only [ite_true,mul_one,FormalMultilinearSeries.comp,_root_.sum_apply,map_sum]
  intro u _ hu
  have hn : u.1 ≠ j := fun he => hu (mem_sigma.mpr ⟨mem_singleton.mpr he,mem_univ _⟩)
  rw [ite_eq_right (by omega),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate
end
