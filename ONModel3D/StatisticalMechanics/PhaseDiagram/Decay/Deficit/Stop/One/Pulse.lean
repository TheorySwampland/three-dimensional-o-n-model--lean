module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Extra

/-! The full observation norm of a one-column table and the elementary contractions
available on its individual grades. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {K m J : ℕ}
  {site : Fin K → V} {Λ : Scale V} {I : Option (Set V)} {τ : Record K → ℕ}

theorem pulse_sq (G : Fin K → Entry V → Unit → ℝ) :
    norm 4 (Lift.pulse site m J Λ I G) ^ 2 =
      ∑ k : Fin K, norm 4 (Lift.cellRows site m J Λ I k (G k)) ^ 2 := by
  rw [unit_sq,Fintype.sum_prod_type]
  simp only [unit_sq]
  rfl

omit [Fintype V] in
theorem pulse_add (F G : Fin K → Entry V → Unit → ℝ) :
    Lift.pulse site m J Λ I (F+G) =
      Lift.pulse site m J Λ I F + Lift.pulse site m J Λ I G := by
  ext ⟨k,a⟩ c
  by_cases h : k.val < Report.final a <;>
    simp [Lift.pulse,Lift.pile,Lift.cellRows,h,mul_add]

omit [Fintype V] in
theorem pulse_neg (F : Fin K → Entry V → Unit → ℝ) :
    Lift.pulse site m J Λ I (-F) = -Lift.pulse site m J Λ I F := by
  ext ⟨k,a⟩ c
  by_cases h : k.val < Report.final a <;> simp [Lift.pulse,Lift.pile,Lift.cellRows,h]

theorem cell_bound {c : ℝ} (hc : 0 ≤ c) (k : Fin K) (F G : Entry V → Unit → ℝ)
    (h : ∀ x : Entry V, |F x ()| ≤ c * |G x ()|) :
    norm 4 (Lift.cellRows site m J Λ I k F) ≤ c * norm 4 (Lift.cellRows site m J Λ I k G) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc (norm_nonneg _ _)) ?_
  rw [unit_sq,mul_pow,unit_sq,mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [Lift.cellRows,Matrix.of_apply]
  split_ifs
  · rw [mul_pow,mul_pow,mul_left_comm (c^2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h (Report.table x)) 2
  · simp

theorem pulse_bound {c : ℝ} (hc : 0 ≤ c) (F G : Fin K → Entry V → Unit → ℝ)
    (h : ∀ k x, |F k x ()| ≤ c * |G k x ()|) :
    norm 4 (Lift.pulse site m J Λ I F) ≤ c * norm 4 (Lift.pulse site m J Λ I G) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc (norm_nonneg _ _)) ?_
  rw [pulse_sq,mul_pow,pulse_sq,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _ _) (cell_bound hc _ _ _ (h k)) 2

theorem cell_enlarge {u : ℝ} (hu : 0 < u) (hv : Λ.v ≤ u)
    (k : Fin K) (F : Entry V → Unit → ℝ) :
    norm 4 (Lift.cellRows site m J (atRadius Λ hu) I k F) ≤
      norm 4 (Lift.cellRows site m J Λ I k F) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _ _) ?_
  rw [unit_sq,unit_sq]
  refine sum_le_sum fun x _ => ?_
  change (if k.val < Report.final x then weight site m J (atRadius Λ hu) I x *
    F (Report.table x) () else 0)^2 ≤
    (if k.val < Report.final x then weight site m J Λ I x * F (Report.table x) () else 0)^2
  rw [radius_weight Λ hu]
  split_ifs
  · rw [mul_assoc,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (factor_le Λ hv x).1 (factor_le Λ hv x).2)
  · exact le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
