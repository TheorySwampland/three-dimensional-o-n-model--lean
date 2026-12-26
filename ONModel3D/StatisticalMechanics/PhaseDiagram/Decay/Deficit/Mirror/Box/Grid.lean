module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.Code

/-! The first endpoint occupies two tangential indices. The exceptional labels need an additional normal index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box

open Finset

variable {f n : ℕ} {D : Finset (Tag f n)}

variable {p : ℤ} {g h H L W R : ℕ} {x : Site}

def span (R W : ℕ) : ℕ := ⌈2 * (R:ℝ) / W⌉₊

def grid (H L : ℕ) : Finset Site :=
  Icc ![0,-(L:ℤ),-(L:ℤ)] ![(H:ℤ),(L:ℤ),(L:ℤ)]

theorem card_grid (H L : ℕ) : #(grid H L) = (H+1) * (2*L+1)^2 := by
  rw [grid, Pi.card_Icc, Fin.prod_univ_three]
  have h₁ : #(Icc 0 (H:ℤ)) = H+1 := by rw [Int.card_Icc]; omega
  have h₂ : #(Icc (-(L:ℤ)) L) = 2*L+1 := by rw [Int.card_Icc]; omega
  change #(Icc 0 (H:ℤ)) * #(Icc (-(L:ℤ)) L) * #(Icc (-(L:ℤ)) L) = _
  rw [h₁, h₂, sq, mul_assoc]

theorem span_mul (R : ℕ) (hW : 1 ≤ W) : 2 * R ≤ span R W * W := by
  have h := (div_le_iff₀ (show 0 < (W:ℝ) by positivity)).1 (Nat.le_ceil (2 * (R:ℝ) / W))
  unfold span
  exact_mod_cast h

theorem grid_mem (hW : 1 ≤ W) (hx : x ∈ front₀ p g h R) (hH : h ≤ H * W) :
    index p W x ∈ grid H (span R W) := by
  obtain ⟨hx₀, hx₀', hx₁, hx₂⟩ := mem_front₀.1 hx
  have hw : 0 < (W:ℤ) := by omega
  have hr : 2 * (R:ℤ) ≤ span R W * (W:ℤ) := by exact_mod_cast span_mul R hW
  have hh : (h:ℤ) ≤ H * (W:ℤ) := by exact_mod_cast hH
  rw [grid, mem_Icc]
  constructor
  · intro c
    rw [index, Int.le_ediv_iff_mul_le hw]
    fin_cases c <;> simp [axis] <;> linarith [(abs_le.1 hx₁).1, (abs_le.1 hx₂).1]
  · intro c
    refine Int.ediv_le_of_le_mul hw ?_
    fin_cases c <;> simp [axis] <;> linarith [(abs_le.1 hx₁).2, (abs_le.1 hx₂).2]

theorem span_bound (hW : 1 ≤ W) (hw : W ≤ R) : (span R W:ℝ) ≤ 3 * ((R:ℝ) / W) := by
  have hx : 1 ≤ (R:ℝ) / W := (one_le_div (by positivity)).2 (by exact_mod_cast hw)
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * (R:ℝ) / W by positivity)
  unfold span
  rw [mul_div_assoc] at h ⊢
  linarith

theorem grid_bound (hW : 1 ≤ W) (hw : W ≤ R) (H : ℕ) :
    (#(grid H (span R W)):ℝ) ≤ ((H:ℝ)+1) * (7 * ((R:ℝ)/W))^2 := by
  have hx : 1 ≤ (R:ℝ) / W := (one_le_div (by positivity)).2 (by exact_mod_cast hw)
  rw [card_grid]
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith [span_bound hW hw]) _) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box
end
