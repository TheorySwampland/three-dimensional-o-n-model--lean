module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Observe

/-! Applying the decomposition of each low factor before the insertion. The identities
hold for an arbitrary finite splitting, in particular a static and a moving matrix for the
first two orders and a single matrix for the third order. See positive/insert.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Pick Old Full)

variable {V C ι ι' : Type} [Fintype ι] [Fintype ι'] {K n : ℕ} (Λ : Scale V)
  (d : ℕ) [NeZero d] (t : Bool)

theorem singleStep_sum (X : ι → Matrix (Fin K) (Fin d → Slot V K) ℝ)
    (H : Matrix (Fin K × Old (Slot V K) n) C ℝ) (j : Fin K) :
    singleStep Λ d t (∑ i, X i) H j = ∑ i, singleStep Λ d t (X i) H j := by
  simp only [singleStep_eq]
  have h : (∑ i, X i) j = fun x => ∑ i, X i j x := funext fun _ => Matrix.sum_apply _ _ _ _
  rw [h,select_sum]

omit [NeZero d] in
theorem doubleStep_sum [NeZero (d+d)] (S : Pick d d)
    (X : ι → Matrix (Fin K) (Fin d → Slot V K) ℝ)
    (Y : ι' → Matrix (Fin K) (Fin d → Slot V K) ℝ)
    (W : Fin K → Matrix (Old (Slot V K) n) C ℝ) (j : Fin K) :
    doubleStep Λ d t S (∑ i, X i) (∑ i, Y i) W j =
      ∑ i, ∑ k, doubleStep Λ d t S (X i) (Y k) W j := by
  simp only [doubleStep_eq,Matrix.sum_apply,sum_mul_sum,select_sum]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
