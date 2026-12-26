module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Input

/-! Recovering the norms before the independent endpoint lift, on still active slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (lowMass shifted Mark Layout)

variable {V : Type} [Fintype V] [DecidableEq V] {K m d : ℕ}
  {site : Fin K → V} {I : Option (Set V)}

/-- The endpoint sum of a homogeneous observation. -/
theorem sheet_sq (site : Fin K → V) (m : ℕ) (I : Option (Set V))
    (U : Fin K → (Fin d → V) → ℝ) :
    norm 2 (Lift.sheet site m I U) ^ 2 = ∑ k, lowMass site m k I (U k) := by
  rw [norm_two_sq]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [← Joint.tagged_sq,norm_two_sq,Fintype.sum_unique]
  rfl

omit [Fintype V] in
theorem mass_lower {k : Fin K} {x : Fin d → V} (hd : d ≤ 3)
    (hx : ∀ i, count site (x i) (k.val+1) < m) :
    1 ≤ 16 * alive site m x (k.val+1) := by
  have h₁ : (1/2:ℝ)^d ≤ alive site m x (k.val+1) := by
    simpa only [alive,prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod₀ (s := (univ : Finset (Fin d))) (f := fun _ => (1/2:ℝ))
        (fun _ _ => by norm_num) (fun a _ => half_le_life (hx a)))
  have h₂ := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hd
  linarith

theorem active_sq {C : Type} [Fintype C] [NeZero d] (hd : d ≤ 3)
    (e : C ≃ (Fin d → V)) (U : Fin K → (Fin d → V) → ℝ)
    (X : Fin K → C → ℝ)
    (h : ∀ k c, X k c ≠ 0 → Lift.test I (e c 0) ∧
      (∀ i, count site (e c i) (k.val+1) < m) ∧ X k c = U k (e c)) :
    ∑ k, ∑ c, X k c ^ 2 ≤ (4 * norm 2 (Lift.sheet site m I U))^2 := by
  rw [mul_pow,sheet_sq,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [lowMass,← Equiv.sum_comp e,mul_sum]
  refine sum_le_sum fun c _ => ?_
  by_cases hx : X k c = 0
  · rw [hx,zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by split_ifs <;>
      first | exact alive_nonneg _ _ | exact le_rfl) (sq_nonneg _))
  obtain ⟨hm,ht,he⟩ := h k c hx
  rw [he,ite_eq_left ((Lift.marked_test I _).mpr hm),← mul_assoc]
  have hm' := mass_lower hd ht
  norm_num
  exact le_mul_of_one_le_left (sq_nonneg _) hm'

/-- Sites as a triple of coordinates. -/
def ternary (V : Type) : (Fin 3 → V) ≃ V × V × V where
  toFun x := (x 0,x 1,x 2)
  invFun x := ![x.1,x.2.1,x.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
