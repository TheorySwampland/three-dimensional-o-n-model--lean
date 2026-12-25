module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut.Clock
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The square sums over the segments, for an adapted division of a square summable matrix and
for a fixed division of a matrix with small fourth sums, and one division for finitely many clocks.
See positive/insert.md (9), the rough estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (within norm_within_le)

section Number

variable {β : Type} [Fintype β]

/-- A square sum and a fourth sum against a small product. -/
theorem product_sum {x y : β → ℝ} {a b δ : ℝ} (hδ : 0 ≤ δ) (hx : ∑ i, x i ^ 2 ≤ a ^ 2)
    (hy : ∑ i, y i ^ 4 ≤ b ^ 4) (h : ∀ i, (x i * y i) ^ 2 ≤ δ) :
    (∑ i, (x i * y i) ^ 2) ^ 3 ≤ (a * b) ^ 4 * δ := by
  set S := ∑ i, (x i * y i) ^ 2
  let U := ∑ i, (x i * y i ^ 2) ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hU : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : S ^ 2 ≤ a ^ 2 * U := by
    have h2 := sum_mul_sq_le_sq_mul_sq univ x fun i => x i * y i ^ 2
    refine le_trans (le_of_eq ?_) (h2.trans (mul_le_mul_of_nonneg_right hx hU))
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have h2 : U ^ 2 ≤ δ * S * b ^ 4 := by
    have h3 := sum_mul_sq_le_sq_mul_sq univ (fun i => (x i * y i) ^ 2) fun i => y i ^ 2
    have h4 : ∑ i, ((x i * y i) ^ 2) ^ 2 ≤ δ * S := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by
        rw [sq ((x i * y i) ^ 2)]; exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
    have h5 : ∑ i, (y i ^ 2) ^ 2 ≤ b ^ 4 :=
      (le_of_eq (sum_congr rfl fun i _ => by ring)).trans hy
    refine le_trans (le_of_eq ?_) (h3.trans (mul_le_mul h4 h5 (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg hδ hS)))
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have h3 : S ^ 3 * S ≤ (a * b) ^ 4 * δ * S := by
    have h4 := pow_le_pow_left₀ (sq_nonneg S) h1 2
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a ^ 4 by positivity)
    calc S ^ 3 * S = (S ^ 2) ^ 2 := by ring
      _ ≤ (a ^ 2 * U) ^ 2 := h4
      _ = a ^ 4 * U ^ 2 := by ring
      _ ≤ a ^ 4 * (δ * S * b ^ 4) := h5
      _ = _ := by ring
  rcases hS.eq_or_lt with h4 | h4
  · rw [← h4, zero_pow three_ne_zero]; positivity
  · exact le_of_mul_le_mul_right h3 h4

/-- Two fourth sums. -/
theorem static_sum {x y : β → ℝ} {a b : ℝ} (hx : ∑ i, x i ^ 4 ≤ a ^ 4)
    (hy : ∑ i, y i ^ 4 ≤ b ^ 4) : ∑ i, (x i * y i) ^ 2 ≤ (a * b) ^ 2 := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (sq_nonneg _) ?_
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun i => x i ^ 2) fun i => y i ^ 2
  have h2 := mul_le_mul hx hy (sum_nonneg fun _ _ => (even_two_mul 2).pow_nonneg _)
    ((even_two_mul 2).pow_nonneg a)
  calc (∑ i, (x i * y i) ^ 2) ^ 2 = (∑ i, x i ^ 2 * y i ^ 2) ^ 2 := by
        congr 1; exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := h1
    _ = (∑ i, x i ^ 4) * ∑ i, y i ^ 4 := by
        congr 1 <;> exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := h2
    _ = _ := by ring

/-- A small power of a fixed cost and of the number of the segments. -/
theorem power_sum {s : β → ℝ} (hs : ∀ i, 0 ≤ s i) {F θ S : ℝ} (hF : 0 ≤ F) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (h : ∑ i, s i ^ 2 ≤ S) : ∑ i, (s i ^ (1-θ) * F ^ θ) ^ 2 ≤
      (Fintype.card β : ℝ) ^ θ * S ^ (1-θ) * F ^ (2*θ) := by
  have h1 : 0 < 1 - θ := by linarith
  have hS : 0 ≤ S := (sum_nonneg fun _ _ => sq_nonneg _).trans h
  have h2 (i : β) : (s i ^ (1-θ) * F ^ θ) ^ 2 = (s i ^ 2) ^ (1-θ) * F ^ (2*θ) := by
    rw [mul_pow, ← Real.rpow_natCast (s i ^ (1-θ)), ← Real.rpow_natCast (F ^ θ),
      ← Real.rpow_mul (hs i), ← Real.rpow_mul hF, ← Real.rpow_natCast (s i), ← Real.rpow_mul (hs i)]
    congr 2 <;> push_cast <;> ring
  simp only [h2]
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hF _)
  let p := (1-θ)⁻¹
  have hp : 1 ≤ p := (one_le_inv₀ h1).mpr (by linarith)
  have hp0 : 0 < p := by linarith
  let f : β → ℝ := fun i => (s i ^ 2) ^ (1-θ)
  have hf (i : β) : 0 ≤ f i := Real.rpow_nonneg (sq_nonneg _) _
  have h3 := Real.rpow_sum_le_const_mul_sum_rpow univ f hp
  have h4 (i : β) : |f i| ^ p = s i ^ 2 := by
    rw [abs_of_nonneg (hf i)]
    exact Real.rpow_rpow_inv (sq_nonneg _) h1.ne'
  simp only [h4, card_univ] at h3
  have h5 : ∑ i, |f i| = ∑ i, f i := sum_congr rfl fun i _ => abs_of_nonneg (hf i)
  rw [h5] at h3
  have h6 : (0:ℝ) ≤ Fintype.card β := Nat.cast_nonneg _
  have h7 := Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg fun i _ => hf i) _)
    (h3.trans (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg h6 _))) h1.le
  rw [Real.rpow_inv_rpow (sum_nonneg fun i _ => hf i) h1.ne',
    Real.mul_rpow (Real.rpow_nonneg h6 _) hS, ← Real.rpow_mul h6] at h7
  have h8 : (p - 1) * (1 - θ) = θ := by
    rw [sub_mul, inv_mul_cancel₀ h1.ne', one_mul]; ring
  rw [h8] at h7
  exact h7

end Number

section Part

variable {O D β : Type} [Fintype O] [Fintype D] [DecidableEq D] [Fintype β] [DecidableEq β] {K : ℕ}

omit [Fintype O] [Fintype D] [DecidableEq D] [Fintype β] in
theorem part_row (time : O → ℕ) (f : ℕ → β) (b : β) (X : Matrix O D ℝ) :
    within time (part K f b) X = within time (part K f b) (rowPart (fun o => f (time o)) b X) := by
  refine Matrix.ext fun o x => ?_
  simp only [within, of_apply, rowPart_apply]
  by_cases h : time o ∈ part K f b
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (mem_part.mp h).2.1]
  · rw [ite_eq_right h, ite_eq_right h]

theorem part_two (time : O → ℕ) (f : ℕ → β) (X : Matrix O D ℝ) :
    ∑ b, norm 2 (within time (part K f b) X) ^ 2 ≤ norm 2 X ^ 2 := by
  classical
  rw [← sum_rowPart_two (fun o => f (time o)) X]
  refine sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg 2 _) ?_ 2
  rw [part_row]
  refine Low.norm_two_le fun o x => ?_
  simp only [within, of_apply]
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

theorem part_four (time : O → ℕ) (f : ℕ → β) (X : Matrix O D ℝ) :
    ∑ b, norm 4 (within time (part K f b) X) ^ 4 ≤ norm 4 X ^ 4 := by
  classical
  refine le_trans (sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg 4 _) ?_ 4)
    (sum_rowPart_four (fun o => f (time o)) X)
  rw [part_row]
  exact norm_within_le time _ _

/-- A division which refines a fixed one keeps the fourth sums of the fixed one, both without the
last steps of the segments. -/
theorem part_fixed {α : Type} [Fintype α] [DecidableEq α] (time : O → ℕ) {f : ℕ → β} {g : ℕ → α}
    (h : ∀ i j, f i = f j → g i = g j) (X : Matrix O D ℝ) :
    ∑ b, norm 4 (within time (part K f b) X) ^ 4 ≤
      ∑ a, norm 4 (within time (part K g a) X) ^ 4 := by
  classical
  have h1 (b : β) : norm 4 (within time (part K f b) X) ^ 4 ≤
      ∑ a, norm 4 (rowPart (fun o => f (time o)) b (within time (part K g a) X)) ^ 4 := by
    rcases (part K f b).eq_empty_or_nonempty with h2 | ⟨j,hj⟩
    · have h3 : within time (part K f b) X = 0 := by
        rw [h2]
        refine Matrix.ext fun o x => ?_
        simp only [within, of_apply, notMem_empty, ite_false, Matrix.zero_apply]
      rw [h3, Schatten.norm_zero (by norm_num), zero_pow four_ne_zero]
      exact sum_nonneg fun _ _ => pow_nonneg (norm_nonneg 4 _) 4
    · refine le_trans ?_ (single_le_sum (f := fun a => norm 4 (rowPart (fun o => f (time o)) b
        (within time (part K g a) X)) ^ 4) (fun _ _ => pow_nonneg (norm_nonneg 4 _) 4)
          (mem_univ (g j)))
      refine pow_le_pow_left₀ (norm_nonneg 4 _) ?_ 4
      have h3 : within time (part K f b) X = within time (part K f b)
          (rowPart (fun o => f (time o)) b (within time (part K g (g j)) X)) := by
        refine Matrix.ext fun o x => ?_
        simp only [within, of_apply, rowPart_apply]
        by_cases h4 : time o ∈ part K f b
        · have h5 := mem_part.mp h4
          have h6 : time o ∈ part K g (g j) := mem_part.mpr ⟨h5.1,
            h _ _ (h5.2.1.trans (mem_part.mp hj).2.1.symm),
            fun h7 => h7 (h _ _ (not_not.mp h5.2.2))⟩
          rw [ite_eq_left h4, ite_eq_left h4, ite_eq_left h5.2.1, ite_eq_left h6]
        · rw [ite_eq_right h4, ite_eq_right h4]
      rw [h3]
      exact norm_within_le time _ _
  refine (sum_le_sum fun b _ => h1 b).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun a _ => sum_rowPart_four _ _

end Part

section Label

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ}

/-- One division for finitely many clocks and a fixed division. -/
theorem common_label {ι : Type} [Fintype ι] {x : ι → ℕ → Ω → ℝ} (hx : ∀ i, ∀ k < K, T.Known k (x i k))
    (h0 : ∀ i k ω, 0 ≤ x i k ω) (M : ℕ) {D : ℝ} (hD : 0 < D) {G : ℕ} (g : ℕ → Fin G)
    (hg : Row.Fibered g) : ∃ (q : ℕ) (f : ℕ → Ω → Fin q), q = (M+1)^Fintype.card ι * G ∧
      (∀ j < K, T.Known j (f j)) ∧ (∀ ω, Row.Fibered fun j => f j ω) ∧
      ∀ ω j j', f j ω = f j' ω →
        (∀ i, Row.tick (x i) M D j ω = Row.tick (x i) M D j' ω) ∧ g j = g j' := by
  classical
  let e := Fintype.equivFin ((ι → Fin (M+1)) × Fin G)
  let F (j : ℕ) (ω : Ω) : (ι → Fin (M+1)) × Fin G := (fun i => Row.tick (x i) M D j ω, g j)
  refine ⟨_,fun j ω => e (F j ω),?_,fun j hj ω ω' h => ?_,fun ω i j k hij hjk h => ?_,
    fun ω j j' h => ?_⟩
  · simp
  · refine congrArg e (Prod.ext (funext fun i => ?_) rfl)
    exact Row.tick_known (hx i) M D hj ω ω' h
  · have h1 := e.injective h
    refine congrArg e (Prod.ext (funext fun l => ?_) ?_)
    · exact Row.tick_fibered (h0 l) M hD ω i j k hij hjk (congrFun (congrArg Prod.fst h1) l)
    · exact hg i j k hij hjk (congrArg Prod.snd h1)
  · have h1 := e.injective h
    exact ⟨fun i => congrFun (congrArg Prod.fst h1) i,congrArg Prod.snd h1⟩

end Label

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
