module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Vector
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Start

/-! The noise of one column, divided into the rows which rise, the low insertions and the rows of a
fixed future, positive/single.md, the section on the rows which go on. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m J : ℕ} {site : Fin K → V}

open scoped Classical in
/-- The restriction of a column to a set of cells. -/
def trim {n : Type} [Fintype n] (R : Set n) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun a => if a ∈ R then z a else 0
      map_add' := fun x y => by
        ext a
        by_cases h : a ∈ R <;> simp [h]
      map_smul' := fun c x => by
        ext a
        by_cases h : a ∈ R <;> simp [h] }

open scoped Classical in
theorem trim_apply {n : Type} [Fintype n] (R : Set n) (z : EuclideanSpace ℝ n) (a : n) :
    trim R z a = if a ∈ R then z a else 0 := rfl

open scoped Classical in
theorem norm_trim {n : Type} [Fintype n] (R : Set n) (z : EuclideanSpace ℝ n) :
    ‖trim R z‖ ^ 2 = ∑ a, if a ∈ R then z a ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun a _ => ?_
  rw [trim_apply,Real.norm_eq_abs,sq_abs]
  split_ifs <;> simp

open scoped Classical in
/-- The noise of a column is paid by the column, the low insertions and the noise on the segments. -/
theorem ascend {A : ℝ} {L T : ℕ} (hL : 1 ≤ L) (H : V → ℕ) {v : ℝ} (hv : 0 < v)
    (hm : ∀ x, count site x K ≤ m) (hJ : J ≤ 2*m) {τ : ℝ} (hτ : 0 ≤ τ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ^ 2 ≤ τ/m) (I : Option (Set V))
    {b : ℕ → Ladder.Walk.Entry V → ℝ}
    (hb : ∀ k r (π : Equiv.Perm (Fin r)) y, b k ⟨r,y ∘ π⟩ = b k ⟨r,y⟩)
    {h x : Fin K → Ladder.Walk.Entry V → ℝ}
    (hh : ∀ k a, h k a = γ k * b k ⟨a.1+1,Fin.cons (site k) a.2⟩ + x k a)
    {ε : Fin K → ℝ} (hε : ∀ k, ε k ^ 2 ≤ 9/4) {B : Type} [Fintype B] (lo hi : B → ℕ)
    (R : B → Set (Cell J K V))
    (hR : ∀ (k : Fin K) (a : Cell J K V), k.val < a.2.2.val → labelWeight site m A L T H v I a ≠ 0 →
      h k (table a) ≠ 0 → ¬ (a.1.val + 1 ≤ J ∧ Rising A L T site H k a.2.1) →
        ∃ i, (lo i ≤ k.val ∧ k.val < hi i) ∧ a ∈ R i) :
    ∑ k : Fin K, ∑ a : Cell J K V, (if k.val < a.2.2.val then
        (labelWeight site m A L T H v I a * (ε k * h k (table a))) ^ 2 else 0) ≤
      9/2 * (16 * Real.exp 1 * τ * v^2) * (∑ a : Cell J K V,
        (labelWeight site m A L T H v I a * b a.2.2.val (table a)) ^ 2) +
      9/2 * (∑ k : Fin K, ∑ a : Cell J K V, if k.val < a.2.2.val then
        (labelWeight site m A L T H v I a * x k (table a)) ^ 2 else 0) +
      ∑ k : Fin K, ∑ i, if lo i ≤ k.val ∧ k.val < hi i then ∑ a : Cell J K V, (if a ∈ R i then
        (if k.val < a.2.2.val then
          (labelWeight site m A L T H v I a * (ε k * h k (table a))) ^ 2 else 0) else 0) else 0 := by
  let c := labelWeight (J := J) site m A L T H v I
  let φ (k r : ℕ) (y : Fin r → V) : ℝ := b k ⟨r,y⟩
  let D (k : Fin K) (a : Cell J K V) : ℝ :=
    if k.val < a.2.2.val then (c a * (ε k * h k (table a))) ^ 2 else 0
  have hD (k) (a) : 0 ≤ D k a := by
    simp only [D]
    split_ifs <;> positivity
  have h₁ := riseRow_le (J := J) (site := site) (m := m) (A := A) (T := T) hL H hv hm hJ hτ
    (s := fun k => γ k ^ 2) (fun k => ⟨sq_nonneg _,(hγ k).2⟩) I (φ := φ) fun k r π y => hb k r π y
  have h₂ (a : Cell J K V) : frozenRow site m A L T H v I φ a = c a * b a.2.2.val (table a) := by
    simp only [frozenRow,c,labelWeight,φ,table]
    split_ifs <;> ring
  have h₃ (k : Fin K) (a : Cell J K V) : D k a ≤ 9/2 * riseRow site m A L T H v (fun k => γ k ^ 2) I φ k a ^ 2 +
      9/2 * (if k.val < a.2.2.val then (c a * x k (table a)) ^ 2 else 0) +
        ∑ i, if lo i ≤ k.val ∧ k.val < hi i then (if a ∈ R i then D k a else 0) else 0 := by
    have p₁ : 0 ≤ 9/2 * riseRow site m A L T H v (fun k => γ k ^ 2) I φ k a ^ 2 := by positivity
    have p₂ : 0 ≤ 9/2 * (if k.val < a.2.2.val then (c a * x k (table a)) ^ 2 else 0) := by
      split_ifs <;> positivity
    have p₃ (i : B) : 0 ≤ if lo i ≤ k.val ∧ k.val < hi i then (if a ∈ R i then D k a else 0) else 0 := by
      split_ifs
      exacts [hD k a,le_rfl,le_rfl]
    have p₄ := sum_nonneg fun i (_ : i ∈ univ) => p₃ i
    by_cases k₁ : k.val < a.2.2.val
    swap
    · have k₂ : D k a = 0 := ite_eq_right k₁
      rw [k₂] at p₄ ⊢
      linarith
    by_cases k₂ : a.1.val + 1 ≤ J ∧ Rising A L T site H k a.2.1
    · have k₃ : riseRow site m A L T H v (fun k => γ k ^ 2) I φ k a =
          c a * (γ k * b k ⟨a.1+1,Fin.cons (site k) a.2.1⟩) := by
        simp only [riseRow,c,labelWeight,φ,Real.sqrt_sq (hγ k).1]
        by_cases k₄ : Marked I a.2.1
        · rw [ite_eq_left ⟨k₁,k₂.1,k₄,k₂.2⟩,ite_eq_left k₄]
          ring
        · rw [ite_eq_right fun h => k₄ h.2.2.1,ite_eq_right k₄,zero_mul]
      have k₅ : D k a ≤ 9/2 * (c a * (γ k * b k ⟨a.1+1,Fin.cons (site k) a.2.1⟩)) ^ 2 +
          9/2 * (c a * x k (table a)) ^ 2 := by
        simp only [D]
        rw [ite_eq_left k₁,hh]
        change (c a * (ε k * (γ k * b k ⟨a.1+1,Fin.cons (site k) a.2.1⟩ + x k (table a)))) ^ 2 ≤ _
        generalize c a = z
        generalize γ k * b k ⟨a.1+1,Fin.cons (site k) a.2.1⟩ = w
        generalize x k (table a) = u
        have k₆ : (z * (ε k * (w + u))) ^ 2 = ε k ^ 2 * (z*w + z*u) ^ 2 := by ring
        rw [k₆]
        have k₇ := mul_le_mul_of_nonneg_right (hε k) (sq_nonneg (z*w + z*u))
        nlinarith [sq_nonneg (z*w - z*u)]
      rw [k₃,ite_eq_left k₁]
      linarith
    · by_cases k₃ : c a = 0 ∨ h k (table a) = 0
      · have k₄ : D k a = 0 := by
          simp only [D,ite_eq_left k₁]
          rcases k₃ with k₃ | k₃ <;> rw [k₃] <;> ring
        rw [k₄] at p₄ ⊢
        linarith
      · push Not at k₃
        obtain ⟨i,hi₁,hi₂⟩ := hR k a k₁ k₃.1 k₃.2 k₂
        have k₄ := single_le_sum (fun i _ => p₃ i) (mem_univ i)
        rw [ite_eq_left hi₁,ite_eq_left hi₂] at k₄
        linarith
  change ∑ k, ∑ a, D k a ≤ _
  refine (sum_le_sum fun k _ => sum_le_sum fun a _ => h₃ k a).trans ?_
  simp only [sum_add_distrib,← mul_sum]
  simp only [h₂] at h₁
  have h₄ : ∑ k : Fin K, ∑ a : Cell J K V, ∑ i, (if lo i ≤ k.val ∧ k.val < hi i then
      (if a ∈ R i then D k a else 0) else 0) = ∑ k : Fin K, ∑ i, if lo i ≤ k.val ∧ k.val < hi i then
        ∑ a : Cell J K V, (if a ∈ R i then D k a else 0) else 0 := by
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · exact sum_const_zero
  rw [h₄]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  have h₅ := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 9/2)
  rw [← mul_assoc] at h₅
  exact h₅

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
