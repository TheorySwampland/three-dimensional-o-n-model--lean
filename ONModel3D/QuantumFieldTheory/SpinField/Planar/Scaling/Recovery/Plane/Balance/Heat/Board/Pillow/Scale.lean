module

public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Comparison scales at even widths and the integer pillow cuts. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Filter
open StatisticalMechanics

theorem comparison {C s : ℝ} (hC : 0 < C) (hs : 0 < s) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Q : ℕ+ → Prop}, (∀ᶠ m in Cylinder.Shape.widths, Q m) →
      ∀ᶠ R : ℕ+ in Cylinder.Shape.widths, ∃ m : ℕ+,
        2*m.val ≤ R.val ∧ (m.val : ℝ) ≤ (R.val : ℝ)/2*s ∧
          4*C*R.val ≤ B*m.val ∧ Q m := by
  let δ : ℝ := min (1/4) (s/8)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ ≤ 1/4 := min_le_left _ _
  have hδs : δ ≤ s/8 := min_le_right _ _
  refine ⟨8*C/δ, by positivity, ?_⟩
  intro Q hQ
  filter_upwards [Cylinder.Skew.choose_even hQ hδ,
    Cylinder.Skew.width_limit.eventually (eventually_ge_atTop (1/δ))] with R hchoose hR
  have hOne : 1 ≤ δ*(R.val : ℝ) :=
    (mul_comm (R.val : ℝ) δ) ▸ (div_le_iff₀ hδ).mp hR
  let p := ⌊2*δ*(R.val : ℝ)⌋₊
  have hp₁ : δ*(R.val : ℝ) ≤ (p : ℝ) := by
    have hp : 2*δ*(R.val : ℝ) < (p : ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hOne,hp]
  have hp₂ : (p : ℝ) ≤ 2*δ*(R.val : ℝ) := Nat.floor_le (by positivity)
  obtain ⟨m,_,hmp,hmR,hmQ⟩ := hchoose p hp₁
  have hm : (m.val : ℝ) ≤ 2*δ*(R.val : ℝ) :=
    (show (m.val : ℝ) ≤ (p : ℝ) by exact_mod_cast hmp).trans hp₂
  have hR₀ : 0 ≤ (R.val : ℝ) := Nat.cast_nonneg _
  refine ⟨m, ?_, ?_, ?_, hmQ⟩
  · have h : 2*(m.val : ℝ) ≤ R.val :=
      by linarith only [hm, mul_le_mul_of_nonneg_right hδr hR₀]
    exact_mod_cast h
  · nlinarith only [hm, mul_le_mul_of_nonneg_right hδs hR₀, mul_nonneg hs.le hR₀]
  · rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith only [mul_le_mul_of_nonneg_left hmR (show 0 ≤ 4*C by positivity)]

theorem quarter {u : ℕ+} (hu : 8 ∣ u.val) :
    ∃ v : ℕ+, u.val = 2*v.val ∧ ∃ q : ℕ, u.val = 4*q ∧ v.val = 2*q := by
  obtain ⟨k,hk⟩ := hu
  have h := u.pos
  let v : ℕ+ := ⟨4*k,by omega⟩
  refine ⟨v, ?_, 2*k, ?_, ?_⟩
  · change u.val = 2*(4*k)
    omega
  · omega
  · change 4*k = 2*(2*k)
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
