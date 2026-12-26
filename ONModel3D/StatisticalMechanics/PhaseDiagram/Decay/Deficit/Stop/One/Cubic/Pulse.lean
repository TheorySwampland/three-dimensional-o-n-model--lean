module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cubic.Select
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Vector

/-! Summing the scalar product of the two live rows in squared norm before taking moments. -/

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

variable {site : Fin K → V} {I : Option (Set V)}
  {U : Fin K → (Fin 3 → V) → ℝ} {G F : Fin K → Entry V → Unit → ℝ} {a b : ℝ}

theorem sheet (I : Option (Set V))
    (h : ∀ j : Fin K, norm 4 (Lift.cellRows site m J Λ I j (G j)) ≤ a) (D : Option (Set V)) :
    (∑ j : Fin K, (norm 2 (oneRow (Lift.tagged site m j D (U j))) *
      norm 4 (Lift.cellRows site m J Λ I j (G j)))^2) ≤
      (norm 2 (Lift.sheet site m D U) * a)^2 := by
  rw [mul_pow,norm_two_sq,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_pow,norm_two_sq,Fintype.sum_unique]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _ _) (h j) 2)
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem pulse (hu : 0 < u) (hv : Λ.v ≤ u/2) (h : ∀ j, Lift.Adds (U j) (G j) (F j))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : ∀ j : Fin K, norm 4 (Lift.cellRows site m J Λ I j (G j)) ≤ a)
    (hb' : ∀ j : Fin K, norm 4 (Lift.cellRows site m J Λ none j (G j)) ≤ b) :
    norm 4 (Lift.pulse site m J (atRadius Λ hu) I F) ≤ 8*(u^3)⁻¹ *
      (norm 2 (Lift.sheet site m none U) * a + norm 2 (Lift.sheet site m I U) * b) := by
  have h₁ := mul_nonneg (norm_nonneg 2 (Lift.sheet site m none U)) ha
  have h₂ := mul_nonneg (norm_nonneg 2 (Lift.sheet site m I U)) hb
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) (add_nonneg h₁ h₂)) ?_
  rw [pulse_sq,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Row.add_sq_sum_le h₁ h₂ (sheet I ha' none) (sheet none hb' I)) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _ _) (cell hu hv (h j) j I) 2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One.Cubic
end
