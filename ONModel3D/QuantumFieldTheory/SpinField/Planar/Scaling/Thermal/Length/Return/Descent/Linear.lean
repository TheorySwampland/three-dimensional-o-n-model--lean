module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Single
import MaximalCorrelation.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Assign.Basic

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open Collision Collision.Cloud
open QFTInfra.LatticeMaximalCorrelation (axisReflection sq_le_of_quadratic)
open Replica.Free (Dose mirrorLegs_append)
open Terminal (tags_append)

variable {ν : State} {i : Fin 3} {k : ℤ} {above : Bool} {U V : Cloud.Vector}

theorem inner_comm (hν : Active ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (U V : Cloud.Vector) :
    inner ν z n i k U V = inner ν z n i k V U := by
  rw [inner_eq, inner_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [mul_comm (U u), ← Active.form_gram hν, ← Active.form_gram hν, Active.form_symm hν]

theorem inner_nonneg (hν : Active ν) (z : UnitFn) (n : ℕ)
    (hU : held (Ring.side i k above) U) : 0 ≤ inner ν z n i k U U := by
  rw [inner_eq]
  refine Active.gram_sum_nonneg (above := !above) hν z n U.support U Prod.fst Prod.snd ?_
  simpa only [held, Bool.not_not] using hU


theorem inner_sub_self {ν : State} (hν : Active ν)
    (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) (U V : Cloud.Vector) :
    inner ν z n i k (U - V) (U - V) =
      inner ν z n i k U U - 2 * inner ν z n i k U V + inner ν z n i k V V := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_comm hν z n i k V U]
  ring


theorem inner_cauchy (hν : Active ν) (z : UnitFn) (n : ℕ)
    (hU : held (Ring.side i k above) U) (hV : held (Ring.side i k above) V) :
    inner ν z n i k U V ^ 2 ≤ inner ν z n i k U U * inner ν z n i k V V := by
  apply sq_le_of_quadratic
  intro t
  have he := inner_nonneg hν z n ((hU.smul t).add hV)
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_comm hν z n i k V U] at he
  exact he.trans_eq (by ring)


theorem gram_legs {ν : State} (hν : Active ν)
    (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) (p l q r a b c d : List Site) :
    Ring.gram ν z n i k (legs true p ++ legs false q) (legs true l ++ legs false r)
      (legs true a ++ legs false c) (legs true b ++ legs false d) =
      site ν z n (l.map (axisReflection i k) ++ a) (p.map (axisReflection i k) ++ b) *
      site ν z n (r.map (axisReflection i k) ++ c) (q.map (axisReflection i k) ++ d) := by
  rw [Ring.gram, Odd.physical_zero hν]
  simp [mirrorLegs_append, mirrorLegs_legs, tags_append, tags_legs]
  simp only [site, legs, List.length_append, List.length_map, pow_add]
  ac_rfl


theorem inner_tensor {ν : State} (hν : Active ν)
    (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) (P N Q R A B C D : List Dose) :
    inner ν z n i k (tensor P N Q R) (tensor A B C D) =
      one ν z n i k P N A B * one ν z n i k Q R C D := by
  simp only [Cloud.inner, sum_tensor, Active.gram_legs hν, one_sample, sample_const_mul, sample_mul]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
