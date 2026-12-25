module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Count

/-! Tables with a part of the cumulants removed, the common form of the Appell
table and of the table corrected to the third order, and the norms of their mixed means.
slow/stratum.md, the two column identity and the second line of (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series
open Tensor (cumulant joint appell third corrected)

variable {Ω V I I' J : Type} [DecidableEq I] [DecidableEq I'] [DecidableEq J]

/-- The coefficients of the orders with the property `p`. -/
def level (p : ℕ → Prop) [DecidablePred p] (k : Series J ℝ) : Series J ℝ := cut (fun A => p #A) k

/-- The table with the cumulants of the orders `p` removed. -/
def removed [Fintype J] (p : ℕ → Prop) [DecidablePred p] (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ)
    (x : J → V) (ω : Ω) : ℝ :=
  wick (level p (cumul E fun i => Q (x i))) (fun i => Q (x i) ω) univ

theorem appell_eq [Fintype J] (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (x : J → V) :
    appell E Q x = removed (fun _ => True) E Q x := by
  ext ω
  refine (corrected_eq _ _ ω).trans (wick_congr _ fun A _ _ => ?_)
  exact (ite_eq_left (e := (0:ℝ)) trivial).symm

theorem third_eq [Fintype J] (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (x : J → V) :
    third E Q x = removed (fun n => n ≤ 3) E Q x := by
  ext ω
  exact corrected_eq _ _ ω

variable (p : ℕ → Prop) [DecidablePred p] (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ)

theorem removed_map [Fintype I] (φ : I ↪ J) (x : J → V) (ω : Ω) :
    wick (level p (cumul E fun i => Q (x i))) (fun i => Q (x i) ω) (univ.map φ) =
      removed p E Q (fun i => x (φ i)) ω := by
  refine (congrArg (fun F : Series I ℝ => F univ) (pull_wick φ _ _)).trans ?_
  refine wick_congr _ fun A _ n => ?_
  simp only [pull, level, cut, card_map]
  split_ifs
  · exact cumulant_map E φ (fun i => Q (x i)) n
  · rfl

theorem removed_block (x : J → V) (B : Finset J) (ω : Ω) :
    wick (level p (cumul E fun i => Q (x i))) (fun i => Q (x i) ω) B =
      removed p E Q (fun i : {i // i ∈ B} => x i) ω := by
  conv_lhs => rw [← map_block B]
  exact removed_map p E Q (block B) x ω

/-- The table of a joint cumulant which is kept for the orders `p` and for blocks with
slots on both sides. -/
def mixed (g : J → Bool) : Family J V := fun A y =>
  if ¬ Within g A ∧ p #A then joint E Q y else 0

theorem mixed_expo (g : J → Bool) (x : J → V) (B : Finset J) :
    expo (cross g (level p (cumul E fun i => Q (x i)))) B =
      expo ((mixed p E Q g).at fun i : {i // i ∈ B} => x i) B := by
  refine expo_congr fun A hA n => ?_
  rw [Family.at, dite_eq_left hA, mixed, cross, cut, level, cut]
  by_cases h : Within g A <;> by_cases k : p #A <;> simp only [h, k, not_true, not_false_iff,
    true_and, false_and, ite_true, ite_false]
  exact cumulant_block E Q x n

variable [Fintype V]

theorem size_bend [Fintype J] (s : J → Prop) [DecidablePred s] (T : (J → V) → ℝ) :
    size (fun z : ({j // s j} → V) × ({j // ¬ s j} → V) => bend s T z.1 z.2) = size T :=
  size_equiv (Equiv.piEquivPiSubtypeProd s fun _ => V).symm T

/-- The square norm bounds the other norms for any choice of the rows. -/
theorem IsCross.bending {B : ∀ {α β : Type} [Fintype α] [Fintype β], (α → β → ℝ) → ℝ → Prop}
    (hB : IsCross B) [Fintype J] (s : J → Prop) [DecidablePred s] (T : (J → V) → ℝ) :
    B (Partition.bend s T) (size T) := by
  have := hB.square (Partition.bend s T)
  rwa [size_bend] at this

/-- The sites of the left slots. -/
def leftPart : (I → V) ≃ ({j : I ⊕ I' // j.isLeft = true} → V) where
  toFun y j := y (j.1.getLeft j.2)
  invFun q i := q ⟨Sum.inl i, rfl⟩
  left_inv y := rfl
  right_inv q := by ext ⟨j, hj⟩; cases j with
    | inl i => rfl
    | inr i => simp at hj

/-- The sites of the right slots. -/
def rightPart : (I' → V) ≃ ({j : I ⊕ I' // ¬ j.isLeft = true} → V) where
  toFun y j := y (j.1.getRight (by simpa using j.2))
  invFun q i := q ⟨Sum.inr i, by simp⟩
  left_inv y := rfl
  right_inv q := by ext ⟨j, hj⟩; cases j with
    | inl i => simp at hj
    | inr i => rfl

omit [DecidableEq I] [DecidableEq I'] [Fintype V] in
theorem bend_elim (T : (I ⊕ I' → V) → ℝ) (y : I → V) (z : I' → V) :
    bend (fun j => j.isLeft = true) T (leftPart y) (rightPart z) = T (Sum.elim y z) := by
  refine congrArg T (funext fun j => ?_)
  cases j with
  | inl i => exact dite_eq_left (rfl : (Sum.inl i : I ⊕ I').isLeft = true)
  | inr i => exact dite_eq_right (by simp : ¬ (Sum.inr i : I ⊕ I').isLeft = true)

variable [Fintype I] [Fintype I']

omit [Fintype V] in
/-- The mean of a product of two tables in another state. -/
theorem mean_pair {E' : (Ω → ℝ) → ℝ} (y : I → V) (z : I' → V)
    (h : Linear E' fun i => Q (Sum.elim y z i)) :
    E' (fun ω => removed p E Q y ω * removed p E Q z ω) =
      ∑ S : Finset (I ⊕ I'), E' (removed p E Q fun i : {i // i ∈ S} => Sum.elim y z i) *
        expo ((mixed p E Q Sum.isLeft).at fun i : {i // i ∈ Sᶜ} => Sum.elim y z i) Sᶜ := by
  have e := mean_groups h Sum.isLeft (level p (cumul E fun i => Q (Sum.elim y z i))) univ
  have l : (univ.filter fun i : I ⊕ I' => i.isLeft = true) =
      univ.map (Function.Embedding.inl : I ↪ I ⊕ I') := by ext i; cases i <;> simp
  have r : (univ.filter fun i : I ⊕ I' => i.isLeft = false) =
      univ.map (Function.Embedding.inr : I' ↪ I ⊕ I') := by ext i; cases i <;> simp
  simp only [Fintype.prod_bool, l, r, removed_map] at e
  refine e.trans ?_
  rw [powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [← compl_eq_univ_sdiff, mixed_expo]
  exact congrArg (· * _) (congrArg E' (funext fun ω => removed_block p E Q _ S ω))

/-- The norm of the mean of a product of two tables, the rows are the slots of the
first one. The blocks with slots on both sides count with this norm, and the
remaining table with its square norm. -/
theorem IsCross.gram {B : ∀ {α β : Type} [Fintype α] [Fintype β], (α → β → ℝ) → ℝ → Prop}
    (hB : IsCross B) {E' : (Ω → ℝ) → ℝ} (h : ∀ x : I ⊕ I' → V, Linear E' fun i => Q (x i))
    {c : Series (I ⊕ I') ℝ} (hc : ∀ A, ¬ Within Sum.isLeft A → p #A →
      B (bend (fun i : {i // i ∈ A} => i.1.isLeft = true) (joint E Q)) (c A)) :
    B (fun (y : I → V) (z : I' → V) => E' fun ω => removed p E Q y ω * removed p E Q z ω)
      (∑ S : Finset (I ⊕ I'), size (fun x : {i // i ∈ S} → V => E' (removed p E Q x)) *
        expo (cross Sum.isLeft (level p c)) Sᶜ) := by
  have k := hB.sum (univ : Finset (Finset (I ⊕ I'))) fun S _ =>
    hB.halves S (fun j => j.isLeft = true)
      (F := fun x : {i // i ∈ S} → V => E' (removed p E Q x))
      (G := fun x : {i // i ∈ Sᶜ} → V => expo ((mixed p E Q Sum.isLeft).at x) Sᶜ)
      (hB.bending _ _) (hB.exponential Sᶜ (c := cross Sum.isLeft (level p c)) (fun j => j.isLeft = true)
        fun A _ _ => ?_)
  · have k := hB.equiv k leftPart rightPart
    refine Eq.mp ?_ k
    congr 1
    ext y z
    rw [mean_pair p E Q y z (h _)]
    exact sum_congr rfl fun S _ => bend_elim _ y z
  · by_cases w : ¬ Within Sum.isLeft A ∧ p #A
    · have e1 : mixed p E Q Sum.isLeft A = joint E Q := funext fun y => ite_eq_left w
      have e2 : cross Sum.isLeft (level p c) A = c A :=
        (ite_eq_left w.1).trans (ite_eq_left w.2)
      rw [e1, e2]
      exact hc A w.1 w.2
    · have e1 : mixed p E Q Sum.isLeft A = fun _ => 0 := funext fun y => ite_eq_right w
      have e2 : cross Sum.isLeft (level p c) A = 0 := by
        by_cases a : Within Sum.isLeft A
        · exact ite_eq_right (not_not.2 a)
        · exact (ite_eq_left a).trans (ite_eq_right fun b => w ⟨a, b⟩)
      rw [e1, e2]
      exact hB.zero

/-- The operator norm of the mean of a product of two tables. -/
theorem gram_bound {E' : (Ω → ℝ) → ℝ} (h : ∀ x : I ⊕ I' → V, Linear E' fun i => Q (x i))
    {c : Series (I ⊕ I') ℝ} (hc : ∀ A, ¬ Within Sum.isLeft A → p #A →
      Bound (bend (fun i : {i // i ∈ A} => i.1.isLeft = true) (joint E Q)) (c A)) :
    Bound (fun (y : I → V) (z : I' → V) => E' fun ω => removed p E Q y ω * removed p E Q z ω)
      (∑ S : Finset (I ⊕ I'), size (fun x : {i // i ∈ S} → V => E' (removed p E Q x)) *
        expo (cross Sum.isLeft (level p c)) Sᶜ) :=
  isCross_bound.gram p E Q h hc

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
