module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cubic.Grade

/-! Returning the product bound from each order to the original endpoint row norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One.Cubic

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Ladder.Insert (Pick Old oneRow)
variable {V : Type} [Fintype V] [DecidableEq V] {k K J m : ℕ} {Λ : Scale V}
  {q u : ℝ}

open Ladder.Lift (Slot)

variable {site : Fin K → V} {I : Option (Set V)} {j : Fin K} {G F : Entry V → Unit → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem scale (Λ : Scale V) (hu : 0 < u) (x : Fin k → V) :
    Lift.scale (atRadius Λ hu) x = (Λ.v/u)^k * Lift.scale Λ x := by
  have hv := Λ.v_pos
  change √(square Λ.A Λ.L Λ.T Λ.height u x) = _
  rw [radius_square Λ hu,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  rfl

omit [Fintype V] in
theorem rows (hu : 0 < u) (z : Old (Slot V K) (J+1)) :
    Lift.rows site m Fin.val (atRadius Λ hu) I j.val G z () =
      (Λ.v/u)^z.1.val * Lift.rows site m Fin.val Λ I j.val G z () := by
  simp only [Lift.rows,of_apply,scale Λ hu]
  split_ifs <;> ring

theorem select (hu : 0 < u) (hv : Λ.v ≤ u/2) (t : Bool) (X : (Fin 3 → Slot V K) → ℝ) :
    norm 4 (Lift.select (atRadius Λ hu) 3 t X
      (Lift.rows site m (Fin.val : Fin (J+1) → ℕ) (atRadius Λ hu) I j.val G)) ≤
      8 * (u^3)⁻¹ * (norm 2 (oneRow X) * norm 4 (Lift.cellRows site m J Λ I j G)) := by
  have hv' := Λ.v_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Lift.norm_rows_le site m Λ J j I G)
      (norm_nonneg 2 (oneRow X))) (by positivity))
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity)
    (mul_nonneg (norm_nonneg _ _) (norm_nonneg _ _))) ?_
  rw [unit_sq,mul_pow,mul_pow (norm 2 _),norm_two_sq,unit_sq,Fintype.sum_sigma,
    Fintype.sum_sigma, Fintype.sum_unique (ι := Unit),mul_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  have hr : Λ.v/u ≤ 1/2 := (div_le_iff₀ hu).mpr (by linarith)
  let Y := fun y : Fin a.val → Slot V K =>
    Lift.rows site m (Fin.val : Fin (J+1) → ℕ) Λ I j.val G ⟨a,y⟩ ()
  simp only [Lift.select,of_apply,Ladder.Insert.insertion,rows hu]
  exact grade (Lift.fine K (atRadius Λ hu)) (Lift.choose 3 t a.val) X Y
    (by positivity) hr

theorem cell (hu : 0 < u) (hv : Λ.v ≤ u/2) {U : (Fin 3 → V) → ℝ}
    (h : Lift.Adds U G F) (j : Fin K) (I : Option (Set V)) :
    norm 4 (Lift.cellRows site m J (atRadius Λ hu) I j F) ≤ 8*(u^3)⁻¹ *
      (norm 2 (oneRow (Lift.tagged site m j none U)) * norm 4 (Lift.cellRows site m J Λ I j G) +
       norm 2 (oneRow (Lift.tagged site m j I U)) * norm 4 (Lift.cellRows site m J Λ none j G)) := by
  rw [Lift.cell_select site m J (atRadius Λ hu) I j h,Fintype.sum_bool]
  simp only [← Lift.rows_old,Lift.tag,Bool.false_eq_true,Bool.not_true,Bool.not_false,
    ite_false,ite_true]
  exact Lift.norm_return_le (Lift.top_out site m J 3) (select hu hv false _) (select hu hv true _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One.Cubic
end
