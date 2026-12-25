module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Norm

/-! One matrix acting in every slot of a table, such as the high frequency
projection of a cell, the restriction to an interval, or a weight. The action respects
tensor products over any partition of the slots. slow/stratum.md and slow/stitch.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series

variable {A J V : Type} {I : A → Type} [Fintype V] [Fintype A] [DecidableEq A]
  [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] [DecidableEq J]

/-- The action of the matrix `M i` in the slot `i`. -/
def act [Fintype J] (M : J → V → V → ℝ) (T : (J → V) → ℝ) (x : J → V) : ℝ :=
  ∑ y : J → V, (∏ i, M i (x i) (y i)) * T y

theorem act_tensor [Fintype J] (e : (Σ a, I a) ≃ J) (M : J → V → V → ℝ)
    (K : ∀ a, (I a → V) → ℝ) (x : J → V) :
    act M (fun x => ∏ a, K a fun i => x (e ⟨a, i⟩)) x =
      ∏ a, act (fun i => M (e ⟨a, i⟩)) (K a) fun i => x (e ⟨a, i⟩) := by
  simp only [act]
  rw [Fintype.prod_sum, ← Equiv.sum_comp (sort e)]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib, ← Equiv.prod_comp e, Fintype.prod_sigma]
  rfl

theorem act_sum [Fintype J] {S : Type} (s : Finset S) (M : J → V → V → ℝ)
    (T : S → (J → V) → ℝ) (x : J → V) :
    act M (fun x => ∑ k ∈ s, T k x) x = ∑ k ∈ s, act M (T k) x := by
  simp only [act, mul_sum]
  exact sum_comm

/-- The action on a family of tables. -/
def Family.act (M : J → V → V → ℝ) (K : Family J V) : Family J V :=
  fun A => Partition.act (fun i : {i // i ∈ A} => M i) (K A)

theorem Family.act_expo {B : Finset J} (M : J → V → V → ℝ) (K : Family J V)
    (x : {i // i ∈ B} → V) :
    Partition.act (fun i : {i // i ∈ B} => M i) (fun x => expo (K.at x) B) x =
      expo ((K.act M).at x) B := by
  simp only [Family.expo_at]
  rw [act_sum]
  refine sum_congr rfl fun π _ => ?_
  exact act_tensor (A := π.parts) (I := fun A => {i // i ∈ A.1}) π.equivSigmaParts.symm
    (fun i => M i) (fun A => K A.1) x

theorem act_halves [Fintype J] (S : Finset J) (M : J → V → V → ℝ)
    (F : ({i // i ∈ S} → V) → ℝ) (G : ({i // i ∈ Sᶜ} → V) → ℝ) (x : J → V) :
    act M (fun x : J → V => F (fun i => x i) * G fun i => x i) x =
      act (fun i : {i // i ∈ S} => M i) F (fun i => x i) *
        act (fun i : {i // i ∈ Sᶜ} => M i) G fun i => x i := by
  have := act_tensor (V := V) (halves S) M (fun b => Bool.rec G F b) x
  simp only [Fintype.prod_bool] at this
  exact this

theorem Bound.transpose {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℝ} {c : ℝ}
    (h : Bound M c) : Bound (fun q p => M p q) c := by
  refine ⟨h.1, fun v u => ?_⟩
  have := h.2 u v
  rw [sum_comm, mul_right_comm] at this
  simpa only [mul_right_comm _ (u _) (v _)] using this

/-- The square norm after the action. -/
theorem size_act [Fintype J] {M : J → V → V → ℝ} {m : J → ℝ}
    (h : ∀ i, Bound (fun v w => M i w v) (m i)) (T : (J → V) → ℝ) :
    size (act M T) ≤ (∏ i, m i) * size T := (bound_pi h).image T

/-- The action on rows and columns. -/
theorem act_bend [Fintype J] (M : J → V → V → ℝ) (s : J → Prop) [DecidablePred s]
    (T : (J → V) → ℝ) (y : {j // s j} → V) (z : {j // ¬ s j} → V) :
    bend s (act M T) y z = ∑ y', ∑ z', (∏ i, M i.1 (y i) (y' i)) * (∏ i, M i.1 (z i) (z' i)) *
      bend s T y' z' := by
  rw [bend, act, ← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd s fun _ => V).symm,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun y' _ => sum_congr rfl fun z' _ => ?_
  congr 1
  rw [← Fintype.prod_subtype_mul_prod_subtype s]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    simp [Equiv.piEquivPiSubtypeProd, i.2]
  · refine prod_congr rfl fun i _ => ?_
    simp [Equiv.piEquivPiSubtypeProd, i.2]

/-- The operator norm after the action. -/
theorem bound_act [Fintype J] {M : J → V → V → ℝ} {m : J → ℝ} (h : ∀ i, Bound (M i) (m i))
    (s : J → Prop) [DecidablePred s] {T : (J → V) → ℝ} {c : ℝ} (hT : Bound (bend s T) c) :
    Bound (bend s (act M T)) ((∏ i, m i) * c) := by
  have hl := bound_pi fun i : {j // s j} => h i
  have hr := bound_pi fun i : {j // ¬ s j} => h i
  refine ⟨mul_nonneg (prod_nonneg fun i _ => (h i).1) hT.1, fun u v => ?_⟩
  have k := hT.2 (fun y' => ∑ y, (∏ i, M i.1 (y i) (y' i)) * u y)
    fun z' => ∑ z, (∏ i, M i.1 (z i) (z' i)) * v z
  have e : ∑ y, ∑ z, bend s (act M T) y z * u y * v z =
      ∑ y', ∑ z', bend s T y' z' * (∑ y, (∏ i, M i.1 (y i) (y' i)) * u y) *
        ∑ z, (∏ i, M i.1 (z i) (z' i)) * v z := by
    simp only [act_bend, sum_mul, mul_sum]
    calc _ = ∑ y, ∑ y', ∑ z, ∑ z', (∏ i, M i.1 (y i) (y' i)) * (∏ i, M i.1 (z i) (z' i)) *
          bend s T y' z' * u y * v z := sum_congr rfl fun y _ => sum_comm
      _ = ∑ y', ∑ y, ∑ z, ∑ z', (∏ i, M i.1 (y i) (y' i)) * (∏ i, M i.1 (z i) (z' i)) *
          bend s T y' z' * u y * v z := sum_comm
      _ = ∑ y', ∑ y, ∑ z', ∑ z, (∏ i, M i.1 (y i) (y' i)) * (∏ i, M i.1 (z i) (z' i)) *
          bend s T y' z' * u y * v z := sum_congr rfl fun y' _ => sum_congr rfl fun y _ => sum_comm
      _ = ∑ y', ∑ z', ∑ y, ∑ z, (∏ i, M i.1 (y i) (y' i)) * (∏ i, M i.1 (z i) (z' i)) *
          bend s T y' z' * u y * v z := sum_congr rfl fun y' _ => sum_comm
      _ = _ := by
          refine sum_congr rfl fun y' _ => sum_congr rfl fun z' _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
  rw [e, ← Fintype.prod_subtype_mul_prod_subtype s]
  refine k.trans ?_
  have a : 0 ≤ (∏ i : {j // s j}, m i) * size u :=
    mul_nonneg (prod_nonneg fun i _ => (h i).1) (size_nonneg u)
  calc _ ≤ c * ((∏ i : {j // s j}, m i) * size u) * ((∏ i : {j // ¬ s j}, m i) * size v) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hl.image u) hT.1) (hr.image v)
          (size_nonneg _) (mul_nonneg hT.1 a)
    _ = (∏ i : {j // s j}, m i) * (∏ i : {j // ¬ s j}, m i) * c * size u * size v := by ring

/-- The restriction of one slot is an action. -/
theorem restrict_eq [Fintype J] [DecidableEq V] (a : J) (U : Set V) [DecidablePred (· ∈ U)]
    (T : (J → V) → ℝ) :
    Tensor.restrict a U T = act (fun i v w => if v = w ∧ (i = a → v ∈ U) then 1 else 0) T := by
  ext x
  rw [act, sum_eq_single_of_mem x (mem_univ x), Tensor.restrict]
  · by_cases h : x a ∈ U
    · rw [ite_eq_left h, prod_eq_one, one_mul]
      intro i _
      exact ite_eq_left ⟨rfl, fun k => k ▸ h⟩
    · rw [ite_eq_right h, prod_eq_zero (mem_univ a), zero_mul]
      exact ite_eq_right fun k => h (k.2 rfl)
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ i), zero_mul]
    exact ite_eq_right fun k => hi k.1.symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
