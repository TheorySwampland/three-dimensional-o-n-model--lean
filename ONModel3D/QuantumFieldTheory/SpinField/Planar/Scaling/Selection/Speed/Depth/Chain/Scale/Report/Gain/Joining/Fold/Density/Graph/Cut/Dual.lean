module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Definition
public import Mathlib.Algebra.DualNumber

/-! The second component of a cut evaluation in the dual numbers
is the variation computed on every occurrence of a slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut WordJet PowerSeries TrivSqZeroExt
open scoped Classical

variable {α β ι R : Type} [CommRing R]

theorem first_product (s : Finset ι) (f : ι → DualNumber R) :
    fst (∏ i ∈ s, f i) = ∏ i ∈ s, fst (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,fst_one]
  | @insert i s hi ih => rw [prod_insert hi,prod_insert hi,fst_mul,ih]

theorem second_product [DecidableEq ι] (s : Finset ι) (f : ι → DualNumber R) :
    snd (∏ i ∈ s, f i) =
      ∑ i ∈ s, snd (f i) * ∏ j ∈ s.erase i, fst (f j) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,snd_one,sum_empty]
  | @insert i s hi ih =>
    rw [prod_insert hi,DualNumber.snd_mul,first_product,ih,sum_insert hi,erase_insert hi,
      add_comm,mul_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
    rw [erase_insert_of_ne hne,prod_insert (fun h => hi (mem_erase.mp h).2)]
    exact mul_left_comm ..

def constants : ℝ →+* DualNumber Direction :=
  (inlHom Direction Direction).comp C

def liftSlot (u v : Slot α β → Direction) (t : Slot α β) : DualNumber Direction :=
  (u t,v t)

variable (u v : Slot α β → Direction) (P : Program α β)

theorem first_finish :
    fst (P.finish constants (liftSlot u v)) = P.finish C u := by
  rw [Program.finish_eq_sum,Program.finish_eq_sum,fst_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [fst_mul,first_product]
  rfl

theorem second_finish :
    snd (P.finish constants (liftSlot u v)) = variation P u v := by
  change _ = terms P u v
  rw [Program.finish_eq_sum,snd_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [DualNumber.snd_mul,second_product,show snd (constants (P.weight i)) = 0 from rfl,
    zero_mul,add_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
