module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Act
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Four

/-! The mean of a product of two corrected tables with a matrix in every slot, in particular with
one slot restricted to a set of sites, slow/start.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series
open Tensor (joint)

variable {Ω V I I' J : Type} [DecidableEq I] [DecidableEq I'] [DecidableEq J]
  [Fintype V] [Fintype I] [Fintype I'] [Fintype J]

/-- The mean of the product of the tables on the left and on the right slots. -/
def pairMean (p : ℕ → Prop) [DecidablePred p] (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ)
    (E' : (Ω → ℝ) → ℝ) (x : I ⊕ I' → V) : ℝ :=
  E' fun ω => removed p E Q (fun i => x (.inl i)) ω * removed p E Q (fun i => x (.inr i)) ω

/-- The mean of the product of two tables with matrices in the slots, the rows are the left
slots. -/
theorem IsCross.gram_act {B : ∀ {α β : Type} [Fintype α] [Fintype β], (α → β → ℝ) → ℝ → Prop}
    (hB : IsCross B) (p : ℕ → Prop) [DecidablePred p] (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ)
    {E' : (Ω → ℝ) → ℝ} (h : ∀ x : I ⊕ I' → V, Linear E' fun i => Q (x i))
    (M : I ⊕ I' → V → V → ℝ) {c : Series (I ⊕ I') ℝ} (hc : ∀ A, ¬ Within Sum.isLeft A → p #A →
      B (bend (fun i : {i // i ∈ A} => i.1.isLeft = true)
        (act (fun i : {i // i ∈ A} => M i) (joint E Q))) (c A)) :
    B (bend (fun j => j.isLeft = true) (act M (pairMean p E Q E')))
      (∑ S : Finset (I ⊕ I'), size (act (fun i : {i // i ∈ S} => M i)
        fun x : {i // i ∈ S} → V => E' (removed p E Q x)) *
          expo (cross Sum.isLeft (level p c)) Sᶜ) := by
  have e : act M (pairMean p E Q E') = fun x => ∑ S : Finset (I ⊕ I'),
      act (fun i : {i // i ∈ S} => M i) (fun x => E' (removed p E Q x)) (fun i => x i) *
        expo ((Family.act M (mixed p E Q Sum.isLeft)).at fun i : {i // i ∈ Sᶜ} => x i) Sᶜ := by
    funext x
    have e1 : pairMean p E Q E' = fun x : I ⊕ I' → V => ∑ S : Finset (I ⊕ I'),
        E' (removed p E Q fun i : {i // i ∈ S} => x i) *
          expo ((mixed p E Q Sum.isLeft).at fun i : {i // i ∈ Sᶜ} => x i) Sᶜ := by
      funext x
      have k : Sum.elim (fun i => x (.inl i)) (fun i => x (.inr i)) = x := by
        funext i; cases i <;> rfl
      have := mean_pair p E Q (fun i => x (.inl i)) (fun i => x (.inr i)) (h _)
      rwa [k] at this
    rw [e1, act_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [act_halves S M (fun x => E' (removed p E Q x))
      (fun x : {i // i ∈ Sᶜ} → V => expo ((mixed p E Q Sum.isLeft).at x) Sᶜ), Family.act_expo]
  rw [e]
  refine hB.sum univ fun S _ => hB.halves S (fun j => j.isLeft = true)
    (F := act (fun i : {i // i ∈ S} => M i) fun x => E' (removed p E Q x))
    (G := fun x : {i // i ∈ Sᶜ} → V => expo ((Family.act M (mixed p E Q Sum.isLeft)).at x) Sᶜ)
    (hB.bending _ _) (hB.exponential Sᶜ (c := cross Sum.isLeft (level p c))
      (fun j => j.isLeft = true) fun A _ _ => ?_)
  by_cases w : ¬ Within Sum.isLeft A ∧ p #A
  · have e1 : mixed p E Q Sum.isLeft A = joint E Q := funext fun y => ite_eq_left w
    have e2 : cross Sum.isLeft (level p c) A = c A :=
      (ite_eq_left w.1).trans (ite_eq_left w.2)
    rw [Family.act, e1, e2]
    exact hc A w.1 w.2
  · have e1 : mixed p E Q Sum.isLeft A = fun _ => 0 := funext fun y => ite_eq_right w
    have e2 : cross Sum.isLeft (level p c) A = 0 := by
      by_cases a : Within Sum.isLeft A
      · exact ite_eq_right (not_not.2 a)
      · exact (ite_eq_left a).trans (ite_eq_right fun b => w ⟨a, b⟩)
    have e3 : act (fun i : {i // i ∈ A} => M i) (fun _ => (0:ℝ)) = fun _ => 0 := by
      funext x; simp [act]
    rw [Family.act, e1, e2, e3]
    exact hB.zero

/-- The matrix of a weight in one slot. -/
def diag [DecidableEq V] (w : V → ℝ) (v v' : V) : ℝ := if v = v' then w v else 0

theorem act_diag [DecidableEq V] (w : J → V → ℝ) (T : (J → V) → ℝ) (x : J → V) :
    act (fun i => diag (w i)) T x = (∏ i, w i (x i)) * T x := by
  rw [act, sum_eq_single x]
  · simp [diag]
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hn
      push Not at hn
      exact hy (funext hn)
    rw [prod_eq_zero (mem_univ i) (ite_eq_right (Ne.symm hi)), zero_mul]
  · exact fun h => absurd (mem_univ x) h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
