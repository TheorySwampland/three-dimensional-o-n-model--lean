module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough.Rate

/-! A single integer size parameter suffices for all partitions and all depths in a layout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough

open Finset

variable {B f n g W R k K : ℕ} {ε b s : ℝ} {A : Layout B f} {D : Finset (Tag f n)}

variable {n₀ : ℕ}

theorem card_tag (D : Finset (Tag f n)) : #D ≤ f+n := by
  simpa only [Tag, Fintype.card_sum, Fintype.card_fin] using card_le_univ D

theorem Scales.size (hs : Scales g W R s) (hn : 2 ≤ n₀)
    (hm : ((f+n:ℕ):ℝ) ≤ (R/W:ℝ)^s) (D : Finset (Tag f n)) :
    ∃ M : ℕ, n₀ ≤ M ∧ 2 * #D ≤ M ∧ ⌊(W:ℝ)/(M:ℝ)^20⌋₊ ≤ g ∧
      (M:ℝ) ≤ ((n₀:ℝ)+1)*(R/W:ℝ)^s := by
  let X := (R/W:ℝ)^s
  have hx : 1 ≤ X := Real.one_le_rpow hs.ratio hs.nonneg
  let M := ⌈n₀ * X⌉₊
  have hM : n₀ * X ≤ (M:ℝ) := Nat.le_ceil _
  have h₀ : (2:ℝ) ≤ n₀ := by exact_mod_cast hn
  have hnM : n₀ ≤ M := Nat.cast_le.1 ((le_mul_of_one_le_right (Nat.cast_nonneg _) hx).trans hM)
  have hMX : X ≤ (M:ℝ) := (le_mul_of_one_le_left (by linarith : 0 ≤ X) (by linarith : 1 ≤ (n₀:ℝ))).trans hM
  refine ⟨M, hnM, ?_, ?_, ?_⟩
  · have hD : 2 * (#D:ℝ) ≤ n₀ * X :=
      mul_le_mul h₀ ((Nat.cast_le.2 (card_tag D)).trans hm) (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast hD.trans hM
  · have h₁ := hx.trans hMX
    have h₂ : X ≤ (M:ℝ)^20 := hMX.trans (le_self_pow₀ h₁ (by decide))
    have h₃ : (W:ℝ)/(M:ℝ)^20 ≤ g :=
      (div_le_iff₀ (by positivity)).2 (hs.gap_mul.trans
        (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)))
    exact Nat.cast_le.1 ((Nat.floor_le (by positivity)).trans h₃)
  · have h₄ : (M:ℝ) < n₀ * X + 1 := Nat.ceil_lt_add_one (by positivity)
    change (M:ℝ) ≤ (n₀+1) * X
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough
end
