module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Gate

/-! The martingale on the rectangles of one layer is small along one path, slow/far.md
(12), the end points, the change of the kept rows, the finite variations and the last steps
of the segments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel)

variable {R C J Λ : Type} [Fintype R] [Fintype C] [Fintype J] [Fintype Λ]


/-- The labels of the segments of times form intervals. -/
def Fibered (lab : ℕ → Λ) : Prop := ∀ i j k, i ≤ j → j ≤ k → lab i = lab k → lab j = lab i

/-- The last step of a segment. -/
def Stop (lab : ℕ → Λ) (j : ℕ) : Prop := lab (j+1) ≠ lab j

omit [Fintype Λ] in
theorem Fibered.stop_inj {lab : ℕ → Λ} (h : Fibered lab) {i j : ℕ} (hi : Stop lab i)
    (hj : Stop lab j) (hij : lab i = lab j) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi hij.symm (not_le.mp hle).le).symm
  obtain rfl | hlt := hle.eq_or_lt
  · rfl
  · exact absurd (h i (i+1) j i.le_succ hlt hij) hi

/-- A convex set of times is an interval. -/
theorem exists_interval {P : ℕ → Prop} {K : ℕ} (hP : ∀ i j k, i ≤ j → j ≤ k → P i → P k → P j)
    (hK : ∀ j, P j → j < K) : ∃ a b, a ≤ b ∧ b ≤ K ∧ ∀ j, P j ↔ a ≤ j ∧ j < b := by
  classical
  by_cases h : ∃ j, P j
  · let s : Finset ℕ := {j ∈ range K | P j}
    have hs : s.Nonempty := by
      obtain ⟨j,hj⟩ := h
      exact ⟨j, mem_filter.mpr ⟨mem_range.mpr (hK j hj), hj⟩⟩
    have h1 := (mem_filter.mp (s.min'_mem hs)).2
    have h2 := (mem_filter.mp (s.max'_mem hs)).2
    have h3 := s.min'_le_max' hs
    refine ⟨s.min' hs, s.max' hs + 1, by omega, hK _ h2, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · have : j ∈ s := mem_filter.mpr ⟨mem_range.mpr (hK j hj), hj⟩
      exact ⟨s.min'_le j this, Nat.lt_succ_of_le (s.le_max' j this)⟩
    · exact hP _ j _ hj.1 (Nat.le_of_lt_succ hj.2) h1 h2
  · exact ⟨0, 0, le_rfl, Nat.zero_le _, fun j => ⟨fun hj => (h ⟨j,hj⟩).elim, fun hj => by omega⟩⟩

/-- One path of the matrix and its pointwise bounds from the time `σ`. -/
structure Rows (σ K : ℕ) (N M F D : ℕ → Matrix R C ℝ) (A : ℕ → Matrix R R ℝ) (ε : ℕ → ℝ)
    (e : C → ℕ) (L : Matrix C C ℝ) (E : Matrix R R ℝ) (S : ℝ) : Prop where
  step : ∀ j, σ ≤ j → j < K → M (j+1) - M j = ε j • N j + F j + D j
  dead : ∀ j ρ c, e c ≤ j → N j ρ c = 0
  symm : ∀ j, (A j)ᵀ = A j
  dom : ∀ j ≤ K, ∀ y x, (∀ c, e c < j → x c = 0) →
    (y ⬝ᵥ M j *ᵥ x)^2 ≤ (y ⬝ᵥ A j *ᵥ y) * (x ⬝ᵥ L *ᵥ x)
  pos : ∀ x, 0 ≤ x ⬝ᵥ L *ᵥ x
  rough : ∀ j ≤ K, ∀ y, ∑ c, ((M j)ᵀ *ᵥ y) c ^ 2 ≤ y ⬝ᵥ E *ᵥ y
  noise : ∀ j < K, ε j ^ 2 ≤ 9/4
  small : ∀ j < K, total (N j) ≤ S

/-- A family of column vectors with intervals of times on which they are alive. -/
structure Family (σ K : ℕ) (e : C → ℕ) (X : Matrix C J ℝ) (lo hi : J → ℕ) (b r : ℝ) : Prop where
  le : ∀ l, lo l ≤ hi l
  le_top : ∀ l, hi l ≤ K
  late : ∀ l, lo l < hi l → σ ≤ lo l
  alive : ∀ l c, lo l < hi l → X c l ≠ 0 → hi l ≤ e c
  nonneg : 0 ≤ b
  op : Op X b
  total_le : total X ≤ r

variable [DecidableEq R]

open scoped Classical in
/-- The sum of a sequence of matrices over the rectangles, without the last steps. -/
def part (A : ℕ → Matrix R R ℝ) (β : ℝ) (lab : ℕ → Λ) (X : Matrix C J ℝ) (lo hi : J → ℕ) (u : ℕ)
    (G : ℕ → Matrix R C ℝ) (p : J × Λ × R) : ℝ :=
  ∑ j ∈ range u, if (lo p.1 ≤ j ∧ j < hi p.1) ∧ lab j = p.2.1 ∧ ¬ Stop lab j then
    (gate A β j *ᵥ (G j *ᵥ X.col p.1)) p.2.2 else 0

variable {σ K : ℕ} {N M F D : ℕ → Matrix R C ℝ} {A : ℕ → Matrix R R ℝ} {ε : ℕ → ℝ} {e : C → ℕ}
  {L : Matrix C C ℝ} {E : Matrix R R ℝ} {S β b r : ℝ} {lab : ℕ → Λ} {X : Matrix C J ℝ}
  {lo hi : J → ℕ}

omit [Fintype J] [Fintype Λ] in
/-- Summation by parts on one interval. -/
theorem abel (h : Rows σ K N M F D A ε e L E S) (x : C → ℝ) {a c : ℕ} (hac : a ≤ c) (ha : σ ≤ a)
    (hc : c ≤ K) : ∑ j ∈ Ico a c, ε j • gate A β j *ᵥ (N j *ᵥ x) =
      gate A β c *ᵥ (M c *ᵥ x) - gate A β a *ᵥ (M a *ᵥ x) +
        ∑ j ∈ Ico a c, (gate A β j - gate A β (j+1)) *ᵥ (M (j+1) *ᵥ x) -
        ∑ j ∈ Ico a c, gate A β j *ᵥ (F j *ᵥ x) - ∑ j ∈ Ico a c, gate A β j *ᵥ (D j *ᵥ x) := by
  induction c, hac using Nat.le_induction with
  | base => simp
  | succ c hac ih =>
    simp only [sum_Ico_succ_top hac]
    rw [ih (by omega)]
    have h1 : ε c • gate A β c *ᵥ (N c *ᵥ x) = gate A β c *ᵥ (M (c+1) *ᵥ x) -
        gate A β c *ᵥ (M c *ᵥ x) - gate A β c *ᵥ (F c *ᵥ x) - gate A β c *ᵥ (D c *ᵥ x) := by
      have h2 : ε c • N c = M (c+1) - M c - F c - D c := by
        rw [h.step c (by omega) (by omega)]; abel
      rw [← mulVec_smul, ← smul_mulVec, h2]
      simp only [sub_mulVec, mulVec_sub]
    rw [h1, sub_mulVec]
    abel

/-- The rows removed between two steps, on the rectangles. -/
theorem change_le (h : Rows σ K N M F D A ε e L E S) (hβ : 0 < β) (hX : Op X b) (hb : 0 ≤ b)
    (P : J × Λ → ℕ → Prop) [∀ p, DecidablePred (P p)] (hP : ∀ l j μ μ', P (l,μ) j → P (l,μ') j → μ = μ')
    (hK : ∀ p j, P p j → j < K) :
    ∑ p : J × Λ, ∑ ρ, (∑ j ∈ range K, if P p j then
      ((gate A β j - gate A β (j+1)) *ᵥ (M (j+1) *ᵥ X.col p.1)) ρ else 0)^2 ≤
        b * (√(#(losses A β K) : ℝ) * √(total E)) := by
  classical
  let w := lost A β K
  have hw : Bessel w := lost_bessel h.symm hβ
  let q : Fin (K+1) × R → J → ℝ := fun μ l => w μ ⬝ᵥ (M μ.1 *ᵥ X.col l)
  have h1 (x : R → ℝ) (j : ℕ) (hj : j < K) : (gate A β j - gate A β (j+1)) *ᵥ x =
      ∑ μ : Fin (K+1) × R, (if μ.1.val = j+1 then w μ ⬝ᵥ x else 0) • w μ := by
    rw [gate, gate, sub_sub_sub_cancel_left, sub_mulVec, peel_mulVec (K := K) (j := j+1) hj,
      peel_mulVec (K := K) hj.le, ← sum_sub_distrib]
    refine sum_congr rfl fun μ _ => ?_
    rw [← sub_smul]
    congr 1
    split_ifs <;> first | omega | simp [w]
  have h2 (p : J × Λ) : ∑ ρ, (∑ j ∈ range K, if P p j then
      ((gate A β j - gate A β (j+1)) *ᵥ (M (j+1) *ᵥ X.col p.1)) ρ else 0)^2 ≤
      ∑ μ : Fin (K+1) × R, if 0 < μ.1.val ∧ P p (μ.1.val-1) then q μ p.1 ^ 2 else 0 := by
    have h3 : (fun ρ => ∑ j ∈ range K, if P p j then
        ((gate A β j - gate A β (j+1)) *ᵥ (M (j+1) *ᵥ X.col p.1)) ρ else 0) =
        ∑ μ : Fin (K+1) × R, (if 0 < μ.1.val ∧ P p (μ.1.val-1) then q μ p.1 else 0) • w μ := by
      ext ρ
      have h4 (j : ℕ) (hj : j ∈ range K) : (if P p j then
          ((gate A β j - gate A β (j+1)) *ᵥ (M (j+1) *ᵥ X.col p.1)) ρ else 0) =
          ∑ μ : Fin (K+1) × R, if μ.1.val = j+1 ∧ P p j then q μ p.1 * w μ ρ else 0 := by
        rw [h1 _ j (mem_range.mp hj), Finset.sum_apply]
        split_ifs with h5
        · refine sum_congr rfl fun μ _ => ?_
          rw [Pi.smul_apply, smul_eq_mul]
          by_cases h6 : μ.1.val = j+1
          · rw [ite_eq_left h6, ite_eq_left ⟨h6,h5⟩]; simp only [q, h6]
          · rw [ite_eq_right h6, ite_eq_right fun h' => h6 h'.1, zero_mul]
        · exact (sum_eq_zero fun μ _ => ite_eq_right fun h' => h5 h'.2).symm
      rw [sum_congr rfl h4, sum_comm, Finset.sum_apply]
      refine sum_congr rfl fun μ _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases h6 : 0 < μ.1.val ∧ P p (μ.1.val-1)
      · rw [ite_eq_left h6, sum_eq_single (μ.1.val-1)]
        · rw [ite_eq_left ⟨by omega, h6.2⟩]
        · intro j _ hj; exact ite_eq_right fun h' => hj (by omega)
        · intro h'; exact absurd (mem_range.mpr (hK p _ h6.2)) h'
      · rw [ite_eq_right h6, zero_mul]
        refine sum_eq_zero fun j _ => ite_eq_right fun h' => h6 ⟨by omega, ?_⟩
        rw [h'.1]; exact h'.2
    have h5 := synthesis hw fun μ : Fin (K+1) × R =>
      if 0 < μ.1.val ∧ P p (μ.1.val-1) then q μ p.1 else 0
    rw [← h3] at h5
    refine h5.trans (le_of_eq (sum_congr rfl fun μ _ => ?_))
    split_ifs <;> simp
  refine (sum_le_sum fun p _ => h2 p).trans ?_
  rw [sum_comm]
  have h3 (μ : Fin (K+1) × R) : (∑ p : J × Λ, if 0 < μ.1.val ∧ P p (μ.1.val-1) then
      q μ p.1 ^ 2 else 0) ≤ b * (w μ ⬝ᵥ E *ᵥ w μ) := by
    have h4 : ∑ l, q μ l ^ 2 ≤ b * (w μ ⬝ᵥ E *ᵥ w μ) := by
      refine le_trans (le_of_eq (sum_congr rfl fun l _ => ?_)) ((hX.transpose hb
        ((M μ.1)ᵀ *ᵥ w μ)).trans (mul_le_mul_of_nonneg_left
          (h.rough μ.1 (Nat.le_of_lt_succ μ.1.isLt) _) hb))
      congr 1
      simp only [q]
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]; rfl
    refine le_trans ?_ h4
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun l _ => ?_
    by_cases h5 : ∃ μ', P (l,μ') (μ.1.val-1)
    · obtain ⟨μ',h5⟩ := h5
      rw [sum_eq_single μ']
      · split_ifs
        · rfl
        · exact sq_nonneg _
      · intro μ'' _ h6
        exact ite_eq_right fun h7 => h6 (hP l _ _ _ h7.2 h5)
      · simp
    · rw [sum_eq_zero fun μ' _ => ite_eq_right fun h6 => h5 ⟨μ',h6.2⟩]
      exact sq_nonneg _
  refine (sum_le_sum fun μ _ => h3 μ).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (lost_energy h.symm hβ E) hb

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
