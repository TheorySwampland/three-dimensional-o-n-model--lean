module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Algebra
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Gram

/-! The mean of a corrected table of one state in terms of the tables of another
state, slow/stitch.md (10): the means of the reference tables times the exponential of the
difference of the removed cumulants. The statement is an identity of families of tables, so
the norms and the actions in the slots follow from the algebra of families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series MeasureTheory
open Tensor (cumulant joint appell third)

variable {Ω V J : Type} [DecidableEq J]

/-- A functional which is linear on all products of the readings. -/
def LinearOn (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) : Prop :=
  ∀ (I : Type) (y : I → V), Linear E fun i => Q (y i)

/-- The value at one configuration. -/
theorem linearOn_eval (Q : V → Ω → ℝ) (ω : Ω) : LinearOn (fun F => F ω) Q :=
  fun _ _ _ _ => rfl

/-- A normalized integral with an integrable weight and bounded readings. -/
theorem linearOn_integral [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ} {Q : V → Ω → ℝ}
    (hw : Integrable w μ) (hQ : ∀ x, AEStronglyMeasurable (Q x) μ) {B : ℝ}
    (hB : ∀ x ω, |Q x ω| ≤ B) (z : ℝ) : LinearOn (fun F => (∫ ω, w ω * F ω ∂μ) / z) Q := by
  intro I y
  refine linear_integral (fun S => ?_) z
  refine hw.mul_bdd (c := ∏ _i ∈ S, B) (Finset.aestronglyMeasurable_fun_prod _ fun i _ => hQ (y i))
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hB _ _

/-- The means of the tables with the cumulants of the orders `p` of the state `E` removed. -/
def meanTable (p : ℕ → Prop) [DecidablePred p] (E E' : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) :
    Family J V := fun _ y => E' (removed p E Q y)

/-- The tables of the cumulants of the orders `p`. -/
def kept (p : ℕ → Prop) [DecidablePred p] (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) : Family J V :=
  fun A y => if p #A then joint E Q y else 0

/-- The negative of a family. -/
def Family.neg (K : Family J V) : Family J V := fun A y => -K A y

variable (p : ℕ → Prop) [DecidablePred p] (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ)

theorem meanTable_eq {E' : (Ω → ℝ) → ℝ} (h : LinearOn E' Q) (x : J → V) (A : Finset J) :
    meanTable p E E' Q A (fun i => x i) =
      (moment E' (fun i => Q (x i)) * expo (-level p (cumul E fun i => Q (x i)))) A := by
  rw [← mean_wick (h J x)]
  exact congrArg E' (funext fun ω => (removed_block p E Q x A ω).symm)

theorem kept_eq (x : J → V) {A : Finset J} (hA : A.Nonempty) :
    kept p E Q A (fun i => x i) = level p (cumul E fun i => Q (x i)) A := by
  rw [kept, level, cut]
  split_ifs
  · exact (cumulant_block E Q x hA).symm
  · rfl

theorem removed_empty {I : Type} [Fintype I] [DecidableEq I] [IsEmpty I] (y : I → V) :
    removed p E Q y = fun _ => 1 := by
  ext ω
  rw [removed, univ_eq_empty, wick_eq, expo_empty]

/-- Every table on a block is the restriction of a table of sites of all slots. -/
theorem exists_extend {A : Finset J} [Nonempty V] (y : {i // i ∈ A} → V) :
    ∃ x : J → V, y = fun i : {i // i ∈ A} => x i := by
  classical
  refine ⟨fun i => if h : i ∈ A then y ⟨i, h⟩ else Classical.arbitrary V, funext fun i => ?_⟩
  exact (dite_eq_left (c := i.1 ∈ A) (t := fun h => y ⟨i.1, h⟩) i.2).symm

theorem Family.at_extend (K : Family J V) (x : J → V) {A S : Finset J} (h : S ⊆ A) :
    K.at (fun i : {i // i ∈ A} => x i) S = K S fun i => x i := K.at_apply _ h

/-- The change of the reference state and of the removed orders. -/
theorem meanTable_change (p₀ : ℕ → Prop) [DecidablePred p₀] (E₀ : (Ω → ℝ) → ℝ)
    {E' : (Ω → ℝ) → ℝ} (h : LinearOn E' Q) :
    (meanTable p E E' Q : Family J V) =
      (meanTable p₀ E₀ E' Q).mul ((kept p₀ E₀ Q).add (kept p E Q).neg).exp := by
  ext A y
  rcases isEmpty_or_nonempty V with hV | hV
  · have hA : A = ∅ := by
      by_contra n
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 n
      exact hV.elim (y ⟨i, hi⟩)
    subst hA
    have : IsEmpty {i : J // i ∈ (∅ : Finset J)} := ⟨fun i => notMem_empty i.1 i.2⟩
    rw [Family.mul, Series.mul_empty, Family.at_apply _ _ subset_rfl, Family.at_apply _ _ subset_rfl,
      Family.exp, expo_empty, mul_one, meanTable, meanTable, removed_empty, removed_empty]
  · obtain ⟨x, rfl⟩ := exists_extend y
    set k := level p (cumul E fun i => Q (x i))
    set k₀ := level p₀ (cumul E₀ fun i => Q (x i))
    have e : moment E' (fun i => Q (x i)) * expo (-k) =
        moment E' (fun i => Q (x i)) * expo (-k₀) * expo (k₀ - k) := by
      rw [mul_assoc, ← expo_add]; congr 2; abel
    rw [meanTable_eq p E Q h, e, Family.mul]
    refine Series.mul_congr (fun S hS => ?_) fun S hS => ?_
    · rw [Family.at_extend _ x hS, meanTable_eq p₀ E₀ Q h]
    · rw [Family.exp_at _ _ hS]
      refine expo_congr fun C hC n => ?_
      rw [Family.at_extend _ x (hC.trans hS), Family.add, Family.neg, kept_eq _ _ _ _ n,
        kept_eq _ _ _ _ n, Series.sub_apply, sub_eq_add_neg]

/-- The mean in the own state is the exponential of the cumulants which are not removed. -/
theorem meanTable_self (h : LinearOn E Q) (h1 : E (fun _ => 1) = 1) :
    (meanTable p E E Q : Family J V) = (kept (fun n => ¬ p n) E Q).exp := by
  ext A y
  rcases isEmpty_or_nonempty V with hV | hV
  · have hA : A = ∅ := by
      by_contra n
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 n
      exact hV.elim (y ⟨i, hi⟩)
    subst hA
    have : IsEmpty {i : J // i ∈ (∅ : Finset J)} := ⟨fun i => notMem_empty i.1 i.2⟩
    rw [Family.exp, expo_empty, meanTable, removed_empty, h1]
  · obtain ⟨x, rfl⟩ := exists_extend y
    rw [meanTable_eq p E Q h, ← expo_cumulant h1, ← expo_add, Family.exp]
    refine expo_congr fun C hC n => ?_
    rw [Family.at_extend _ x hC, kept_eq _ _ _ _ n]
    by_cases k : p #C <;> simp [level, cut, k]

/-- The norm of a table of one state by the tables of another one. -/
theorem mass_change [Fintype V] (p₀ : ℕ → Prop) [DecidablePred p₀] (E₀ : (Ω → ℝ) → ℝ)
    {E' : (Ω → ℝ) → ℝ} (h : LinearOn E' Q) (M : J → V → V → ℝ) (A : Finset J) :
    ((meanTable p E E' Q : Family J V).act M).mass A ≤
      (((meanTable p₀ E₀ E' Q).act M).mass *
        (((kept p₀ E₀ Q).add (kept p E Q).neg).act M).exp.mass) A := by
  rw [meanTable_change p E Q p₀ E₀ h, Family.act_mul, Family.act_exp]
  exact Family.mass_mul _ _ A

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
