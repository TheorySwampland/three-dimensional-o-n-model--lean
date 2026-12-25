module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Count

/-! The mean of the table corrected to the third order, by the tables of a reference
state: the first part is the Appell table of the reference state, the others are the
exponentials of the higher cumulants of the reference state and of the differences of the
cumulants of the orders one, two and three. slow/stitch.md (10) and (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series
open Tensor (joint)
open _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric (layerAt OpBound)

variable {J V Ω : Type} [DecidableEq J]

/-- The five factors. -/
theorem mean_third_split {E : (Ω → ℝ) → ℝ} (E₀ : (Ω → ℝ) → ℝ) {Q : V → Ω → ℝ}
    (h : LinearOn E Q) :
    (meanTable (fun n => n ≤ 3) E E Q : Family J V) =
      (meanTable (fun _ => True) E₀ E Q).mul ((kept (fun n => ¬ n ≤ 3) E₀ Q).exp.mul
        ((lay E E₀ Q 1).exp.mul ((lay E E₀ Q 2).exp.mul (lay E E₀ Q 3).exp))) := by
  rw [meanTable_change _ E Q (fun _ => True) E₀ h, ← Family.exp_add, ← Family.exp_add,
    ← Family.exp_add]
  congr 1
  refine Family.exp_congr fun A hA => ?_
  have := card_pos.2 hA
  ext y
  simp only [Family.add, Family.neg, kept, lay]
  rcases (by omega : #A = 1 ∨ #A = 2 ∨ #A = 3 ∨ 3 < #A) with c | c | c | c
  · simp [c, sub_eq_add_neg]
  · simp [c, sub_eq_add_neg]
  · simp [c, sub_eq_add_neg]
  · simp [not_le.2 c, show #A ≠ 1 by omega, show #A ≠ 2 by omega, show #A ≠ 3 by omega]

variable [Fintype V]

/-- The bounds of the reference table and of the differences, with the matrix `H` in all slots
and with the matrix `L` in one of them. -/
structure Bounds (E E₀ : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (H L : V → V → ℝ) (j : ℕ)
    (a b θ : ℝ) : Prop where
  first : ∀ m ≤ j, size (act (fun _ : Fin m => H) fun x => E (removed (fun _ => True) E₀ Q x)) ≤
    a * b ^ m * third m
  first' : ∀ m ≤ j, ∀ k, size (act (marked H L k) fun x : Fin m → V =>
    E (removed (fun _ => True) E₀ Q x)) ≤ θ * (a * b ^ m * third m)
  high : ∀ m ≤ j, 4 ≤ m → size (act (fun _ : Fin m => H) (joint E₀ Q)) ≤ (b / j) ^ m
  high' : ∀ m ≤ j, 4 ≤ m → ∀ k : Fin m, size (act (marked H L k) (joint E₀ Q)) ≤ θ * (b / j) ^ m
  low : ∀ r, 1 ≤ r → r ≤ 3 → size (act (fun _ : Fin r => H) (gap E E₀ Q)) ≤ b ^ r
  low' : ∀ r, 1 ≤ r → r ≤ 3 → ∀ k : Fin r, size (act (marked H L k) (gap E E₀ Q)) ≤ θ * b ^ r
  top : ∀ r, 2 ≤ r → r ≤ 3 → ∀ k : Fin r,
    OpBound k (act (fun _ : Fin r => H) (gap E E₀ Q)) (b ^ r * (j:ℝ) ^ (-100 : ℝ))

variable {E E₀ : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {H L : V → V → ℝ} {j : ℕ} {a b θ : ℝ}

theorem factor_nonneg (hb : 0 ≤ b) (hθ : 0 ≤ θ) (s i : J) : 0 ≤ factor b θ s i := by
  unfold factor; split_ifs <;> positivity

theorem Bounds.grows_first (h : Bounds E E₀ Q H L j a b θ) (s : J) :
    Grows ((meanTable (fun _ => True) E₀ E Q).act (marked H L s)).mass a (factor b θ s) j := by
  intro A hA
  refine ⟨Family.mass_nonneg _ _, ?_⟩
  refine (mass_marked (T := fun x => E (removed (fun _ => True) E₀ Q x)) (fun e y => ?_)
    (h.first _ hA) (h.first' _ hA)).trans (le_of_eq ?_)
  · rw [removed_equiv]; rfl
  · rw [prod_factor]; ring

theorem Bounds.grows_high (h : Bounds E E₀ Q H L j a b θ) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (s : J) :
    Grows ((kept (fun n => ¬ n ≤ 3) E₀ Q).act (marked H L s)).exp.mass 1 (factor b θ s) j := by
  intro A hA
  refine ⟨Family.mass_nonneg _ _, (Family.mass_exp _ A).trans ?_⟩
  have key : ∀ B ⊆ A, B.Nonempty →
      0 ≤ ((kept (fun n => ¬ n ≤ 3) E₀ Q).act (marked H L s)).mass B ∧
      ((kept (fun n => ¬ n ≤ 3) E₀ Q).act (marked H L s)).mass B ≤
        ∏ i ∈ B, factor (b / j) θ s i := by
    intro B hB n
    refine ⟨Family.mass_nonneg _ _, ?_⟩
    have hj := (card_le_card hB).trans hA
    by_cases c : #B ≤ 3
    · have : kept (fun n => ¬ n ≤ 3) E₀ Q B = fun _ => 0 := by
        ext y; exact ite_eq_right (not_not.2 c)
      rw [Family.mass, Family.act, this]
      have z : act (fun i : {i // i ∈ B} => marked H L s i) (fun _ => (0:ℝ)) = fun _ => 0 := by
        ext x; simp [act]
      rw [z]
      simpa [size] using prod_nonneg fun i _ => factor_nonneg (by positivity) hθ s i
    · rw [prod_factor]
      refine mass_marked (T := joint E₀ Q) (fun e y => ?_) (h.high _ hj (by omega))
        (h.high' _ hj (by omega))
      have : Nonempty (Fin #B) := ⟨⟨0, card_pos.2 n⟩⟩
      rw [joint_equiv]; exact (ite_eq_left c).symm
  refine (expo_le key).trans ?_
  rw [prod_factor, prod_factor, one_mul, div_pow]
  rcases A.eq_empty_or_nonempty with rfl | n
  · simp [third]
  have hj : (0:ℝ) < j := by exact_mod_cast (card_pos.2 n).trans_le hA
  have q : (#A : ℝ) ^ #A ≤ (j:ℝ) ^ #A := by gcongr
  have w : 0 ≤ (if s ∈ A then θ else 1) := by split_ifs <;> positivity
  calc _ = ((#A : ℝ) ^ #A / (j:ℝ) ^ #A) * ((if s ∈ A then θ else 1) * b ^ #A) := by ring
    _ ≤ 1 * ((if s ∈ A then θ else 1) * b ^ #A) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg w (by positivity))
        exact (div_le_one (by positivity)).2 q
    _ ≤ _ := by
        rw [one_mul]
        exact le_mul_of_one_le_right (mul_nonneg w (by positivity)) (one_le_third _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
