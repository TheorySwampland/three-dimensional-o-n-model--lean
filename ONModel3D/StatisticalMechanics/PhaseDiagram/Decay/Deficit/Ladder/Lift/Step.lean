module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Twin

/-! Observation rows of an insertion as increments at labelled times. The labels are the
actual finite report times, so there is one summand at each valid time. See positive/insert.md
(8), (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Pick Old Full Split insertion arrange driftStep twinStep)

variable {V C : Type} {K n d : ℕ} (Λ : Scale V) (d : ℕ) [NeZero d] (t : Bool)

/-- The increment of a single insertion at time `k`. -/
def singleStep (X : Matrix (Fin K) (Fin d → Slot V K) ℝ)
    (H : Matrix (Fin K × Old (Slot V K) n) C ℝ) (k : ℕ) :
    Matrix (Full (Slot V K) d n) C ℝ :=
  Matrix.of (insertion (fine K Λ) (choose d t) (driftStep Fin.val X H k))

/-- The increment of a double insertion at time `k`. -/
def doubleStep [NeZero (d+d)] (S : Pick d d) (X Y : Matrix (Fin K) (Fin d → Slot V K) ℝ)
    (W : Fin K → Matrix (Old (Slot V K) n) C ℝ) (k : ℕ) :
    Matrix (Full (Slot V K) (d+d) n) C ℝ :=
  Matrix.of (insertion (fine K Λ) (choose (d+d) t) (arrange (order S) (twinStep Fin.val X Y W k)))

theorem singleStep_eq (X : Matrix (Fin K) (Fin d → Slot V K) ℝ)
    (H : Matrix (Fin K × Old (Slot V K) n) C ℝ) (j : Fin K) :
    singleStep Λ d t X H j = select Λ d t (X j) (Matrix.of fun y c => H (j,y) c) := by
  unfold singleStep select
  congr 2
  funext q c
  exact sum_eq_single_of_mem j (mem_filter.mpr ⟨mem_univ _, rfl⟩) fun i hi h =>
    (h (Fin.ext (mem_filter.mp hi).2)).elim

omit [NeZero d] in
theorem doubleStep_eq [NeZero (d+d)] (S : Pick d d) (X Y : Matrix (Fin K) (Fin d → Slot V K) ℝ)
    (W : Fin K → Matrix (Old (Slot V K) n) C ℝ) (j : Fin K) :
    doubleStep Λ d t S X Y W j = select Λ (d+d) t
      (fun x => X j (S.split x).1 * Y j (S.split x).2) (W j) := by
  unfold doubleStep select
  congr 2
  funext q c
  change twinStep Fin.val X Y W j ⟨q.1,q.2.1 ∘ order S,q.2.2⟩ _ = _
  simp only [twinStep, Fin.val_inj, sum_filter, sum_ite_eq', mem_univ, ite_true, Function.comp_apply,
    order_left, order_right, Pick.split_apply]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
