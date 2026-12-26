module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Slice
import Mathlib.Tactic

/-! Integrability on a clipped path and comparison with the product of the
uniform likelihood and count bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}

variable {rev : Bool} {j : Fin m} {i : ι}
  {G M : Column m → ℝ} {H : State Unit → ℝ}
variable {B C : ℝ}

theorem Comparable.density (hb : Comparable K 2 B G) (hK : 0 < K) (hB : 0 ≤ B)
    (w : Column m) : 0 ≤ χ K w () * G w ∧ χ K w () * G w ≤ B := by
  by_cases hw : maximum w () < K
  · have hu := hb w hw
    exact ⟨mul_nonneg (χ_nonneg _ _ _) hu.1,
      (mul_le_of_le_one_left hu.1 (χ_le_one _ _ _)).trans hu.2.1⟩
  rw [χ_eq_zero hK (le_of_not_gt hw),zero_mul]
  exact ⟨le_rfl,hB⟩

theorem Comparable.integrable (hb : Comparable K 2 B G) (hK : 0 < K) (hB : 0 ≤ B)
    (hG : Measurable G) (Δ : ℝ) :
    Integrable (fun w => χ K w () * G w) (law m Unit Δ) :=
  Integrable.of_bound (((continuous_χ K ()).measurable.mul hG).aestronglyMeasurable) B
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hb.density hK hB w).1]
      exact (hb.density hK hB w).2)

theorem Comparable.product (hb : Comparable K 2 B G) (hc : Comparable K A C M)
    (hK : 0 < K) (hB : 0 ≤ B) (hC : 0 ≤ C) (w : Column m) :
    0 ≤ M w * (χ K w () * G w) ∧ M w * (χ K w () * G w) ≤ C*B := by
  by_cases hw : maximum w () < K
  · exact ⟨mul_nonneg (hc w hw).1 (hb.density hK hB w).1, mul_le_mul (hc w hw).2.1
      (hb.density hK hB w).2 (hb.density hK hB w).1 hC⟩
  rw [χ_eq_zero hK (le_of_not_gt hw),zero_mul,mul_zero]
  exact ⟨le_rfl,mul_nonneg hC hB⟩

theorem Comparable.integrable_product (hb : Comparable K 2 B G) (hc : Comparable K A C M)
    (hK : 0 < K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hG : Measurable G) (hM : Measurable M) (Δ : ℝ) :
    Integrable (fun w => M w * (χ K w () * G w)) (law m Unit Δ) :=
  Integrable.of_bound ((hM.mul ((continuous_χ K ()).measurable.mul hG)).aestronglyMeasurable)
    (C*B) (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hb.product hc hK hB hC w).1]
      exact (hb.product hc hK hB hC w).2)

theorem Comparable.mass_le (hb : Comparable K 2 B G) (hc : Comparable K A C M)
    (hK : 0 < K) (hB : 0 ≤ B) (hC : 0 ≤ C) (hG : Measurable G) (hM : Measurable M)
    (hκ : 1/2 ≤ κ m Δ K) :
    C*B ≤ 4*A * ∫ w, M w * (χ K w () * G w) ∂law m Unit Δ := by
  have hp (w : Column m) : C*B * χ K w () ≤ 2*A * (M w * (χ K w () * G w)) := by
    by_cases hw : maximum w () < K
    · have h₁ := (hc w hw).2.2
      have h₂ := (hb w hw).2.2
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul h₁ h₂ hB (hC.trans h₁)) (χ_nonneg _ _ _)).trans_eq (by ring)
    simp [χ_eq_zero hK (le_of_not_gt hw)]
  have hi := hb.integrable_product hc hK hB hC hG hM Δ
  have hu := integral_mono ((integrable_χ m Δ K ()).const_mul (C*B)) (hi.const_mul (2*A)) hp
  rw [integral_const_mul,integral_const_mul] at hu
  have he := mul_le_mul_of_nonneg_left hκ (mul_nonneg hC hB)
  unfold κ at he
  linarith only [hu,he]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end
