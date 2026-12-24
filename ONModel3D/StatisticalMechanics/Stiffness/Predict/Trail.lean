module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Frame
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Trail
import Mathlib.Tactic

/-! The average of a trail sum over one random slot, dimer-hit/color-wick.md,
lines 194–205. A trail through the slot reads it exactly twice, so the Cauchy
inequality replaces both edge weights by their root mean squares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset FixedCenter.Large.Wick

variable {τ : Type*} [DecidableEq τ]

theorem trail_congr_weight {q q' : τ → τ → ℝ} {j : τ} {φ φ' : Finset τ → ℝ} {T : Finset τ} {b : τ}
    (hb : b ∉ T) (hj : j ∉ T) (hbj : b ≠ j)
    (hq : ∀ c ∈ insert b T, ∀ d ∈ insert j T, c ≠ d → q c d = q' c d)
    (hφ : ∀ A ⊆ T, φ A = φ' A) : trail q j φ T b = trail q' j φ' T b := by
  induction hn : T.card using Nat.strong_induction_on generalizing T b with
  | _ n ih =>
    subst hn
    rw [trail_eq, trail_eq q', hφ T subset_rfl, hq b (mem_insert_self _ _) j (mem_insert_self _ _) hbj]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [hq b (mem_insert_self _ _) x (mem_insert_of_mem hx) fun h => hb (h ▸ hx),
      ih _ (card_erase_lt_of_mem hx) (notMem_erase x T) (fun h => hj (mem_of_mem_erase h))
        (fun h => hj (h ▸ hx)) (fun c hc d hd => hq c ?_ d ?_)
        (fun A hA => hφ A (hA.trans (erase_subset _ _))) rfl]
    · rw [insert_erase hx] at hc
      exact mem_insert_of_mem hc
    · rcases mem_insert.mp hd with rfl | hd
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_of_mem_erase hd)

theorem trail_nonneg {q : τ → τ → ℝ} (hq : ∀ s t, 0 ≤ q s t) (j : τ) {φ : Finset τ → ℝ}
    (h : ∀ T, 0 ≤ φ T) (T : Finset τ) (b : τ) : 0 ≤ trail q j φ T b := by
  have h1 := trail_mono hq j (φ := fun _ => 0) h T b
  have h2 := trail_smul q j (0:ℝ) (fun _ => (1:ℝ)) T b
  simp only [smul_eq_mul, zero_mul] at h2
  rwa [h2] at h1

theorem trail_mono_weight {q q' : τ → τ → ℝ} (hq : ∀ s t, 0 ≤ q s t) (h : ∀ s t, q s t ≤ q' s t)
    (j : τ) {φ : Finset τ → ℝ} (hφ : ∀ T, 0 ≤ φ T) (T : Finset τ) (b : τ) :
    trail q j φ T b ≤ trail q' j φ T b := by
  have hq' : ∀ s t, 0 ≤ q' s t := fun s t => (hq s t).trans (h s t)
  induction hn : T.card using Nat.strong_induction_on generalizing T b with
  | _ n ih =>
    subst hn
    rw [trail_eq, trail_eq q']
    refine add_le_add (mul_le_mul_of_nonneg_right (h b j) (hφ T)) (sum_le_sum fun x hx => ?_)
    exact mul_le_mul (h b x) (ih _ (card_erase_lt_of_mem hx) _ _ rfl) (trail_nonneg hq j hφ _ _)
      (hq' b x)

variable {Ω : Type*} [Fintype Ω] {q : Ω → τ → τ → ℝ} {q' : τ → τ → ℝ}
  {φ : Ω → Finset τ → ℝ} {φ' : Finset τ → ℝ} {a j : τ}

/-- The average over the slot `a` of a trail sum with random weights. -/
theorem avg_trail_le (h0 : ∀ b c, 0 ≤ q' b c) (hφ0 : ∀ T, 0 ≤ φ' T)
    (h1 : ∀ s b c, b ≠ a → c ≠ a → q s b c = q' b c)
    (h2 : ∀ b, b ≠ a → avg (fun s => q s b a ^ 2) ≤ q' b a ^ 2)
    (h2' : ∀ c, c ≠ a → avg (fun s => q s a c ^ 2) ≤ q' a c ^ 2)
    (h3 : ∀ T, avg (fun s => φ s T) ≤ φ' T) (h4 : ∀ s T, a ∉ T → φ s T = φ' T)
    (hj : j ≠ a) {T : Finset τ} (hjT : j ∉ T) {b : τ} (hb : b ≠ a) (hbT : b ∉ T) (hbj : b ≠ j) :
    avg (fun s => trail (q s) j (φ s) T b) ≤ trail q' j φ' T b := by
  have hα (T : Finset τ) (hT : a ∉ T) (hjT : j ∉ T) (b : τ) (hb : b ≠ a) (hbT : b ∉ T) (hbj : b ≠ j)
      (s : Ω) : trail (q s) j (φ s) T b = trail q' j φ' T b := by
    refine trail_congr_weight hbT hjT hbj (fun c hc d hd _ => h1 s c d ?_ ?_)
      fun A hA => h4 s A fun h => hT (hA h)
    · rintro rfl
      rcases mem_insert.mp hc with h | h
      exacts [hb h.symm, hT h]
    · rintro rfl
      rcases mem_insert.mp hd with h | h
      exacts [hj h.symm, hT h]
  have hγ (T : Finset τ) (hT : a ∉ T) (hjT : j ∉ T) {g : Ω → ℝ} {g' : ℝ} (hg' : 0 ≤ g')
      (hg : avg (fun s => g s ^ 2) ≤ g' ^ 2) :
      avg (fun s => g s * trail (q s) j (φ s) T a) ≤ g' * trail q' j φ' T a := by
    have e (s : Ω) : g s * trail (q s) j (φ s) T a = φ' T * (g s * q s a j) +
        ∑ x ∈ T, trail q' j φ' (T.erase x) x * (g s * q s a x) := by
      rw [trail_eq, h4 s T hT, smul_eq_mul, mul_add, mul_sum]
      congr 1
      · ring
      · refine sum_congr rfl fun x hx => ?_
        rw [hα (T.erase x) (fun h => hT (mem_of_mem_erase h)) (fun h => hjT (mem_of_mem_erase h)) x
          (fun h => hT (h ▸ hx)) (notMem_erase x T) (fun h => hjT (h ▸ hx)) s, smul_eq_mul]
        ring
    simp only [e]
    rw [avg_add, avg_const_mul, avg_sum, trail_eq, mul_add, smul_eq_mul, mul_sum]
    refine add_le_add ?_ (sum_le_sum fun x hx => ?_)
    · refine (mul_le_mul_of_nonneg_left (avg_mul_le hg' (h0 a j) hg (h2' j hj)) (hφ0 T)).trans_eq ?_
      ring
    · rw [avg_const_mul, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left (avg_mul_le hg' (h0 a x) hg
        (h2' x fun h => hT (h ▸ hx))) (trail_nonneg h0 j hφ0 _ _)).trans_eq ?_
      ring
  induction hn : T.card using Nat.strong_induction_on generalizing T b with
  | _ n ih =>
    subst hn
    have e (s : Ω) : trail (q s) j (φ s) T b = q' b j * φ s T +
        ∑ x ∈ T, q s b x * trail (q s) j (φ s) (T.erase x) x := by
      rw [trail_eq, h1 s b j hb hj]
      rfl
    simp only [e]
    rw [avg_add, avg_const_mul, avg_sum, trail_eq, smul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (h3 T) (h0 b j)) (sum_le_sum fun x hx => ?_)
    rw [smul_eq_mul]
    by_cases hxa : x = a
    · subst hxa
      exact hγ _ (notMem_erase x T) (fun h => hjT (mem_of_mem_erase h)) (h0 b x) (h2 b hb)
    · simp only [h1 _ b x hb hxa]
      rw [avg_const_mul]
      exact mul_le_mul_of_nonneg_left (ih _ (card_erase_lt_of_mem hx)
        (fun h => hjT (mem_of_mem_erase h)) hxa (notMem_erase x T) (fun h => hjT (h ▸ hx)) rfl) (h0 b x)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
