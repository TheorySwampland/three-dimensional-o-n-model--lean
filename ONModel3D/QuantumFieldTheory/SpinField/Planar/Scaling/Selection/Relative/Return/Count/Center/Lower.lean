module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Center
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! A confined word with a small layer diameter can be counted at
every tangential center within one mesh box of a fixed layer hit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph ordinary tested)
open Equator.Arm.Opening.Guard
open Equator.Arm.Opening.Guard.Hole (crossing)
open scoped ENNReal Classical

variable {Λ : Finset Site} {z : ℤ} {N l t R : ℕ} {a b : ↥Λ} {s : Finset ↥Λ}
local notation "G" => freeGraph betaChi_pos.le Λ

theorem center_card (hN : s ∈ inBox N) (ht : s ∈ tight z t)
    (hu : ∃ u ∈ s, u.val 0 = z) (hR : t + l ≤ R) :
    (2 * l + 1)^2 ≤ ((slice (N + l) z).filter fun c => s ∈ touch c l ∩ confined z c R).card := by
  obtain ⟨u, hu, huz⟩ := hu
  let I := Finset.Icc (-(l : ℤ)) (l : ℤ)
  have hI : I.card = 2 * l + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  let offset (d : ℤ × ℤ) : Site := ![0, d.1, d.2]
  let center (d : ℤ × ℤ) : Site := u.val - offset d
  rw [← show (I ×ˢ I).card = (2 * l + 1)^2 by rw [card_product, hI, pow_two]]
  refine card_le_card_of_injOn center ?_ ?_
  · intro d hd
    obtain ⟨hd₁, hd₂⟩ := mem_product.mp hd
    have hbox : offset d ∈ box l := by
      rw [box_mem_iff]
      intro j
      fin_cases j
      · simp [offset]
      · simpa [offset] using mem_Icc.mp hd₁
      · simpa [offset] using mem_Icc.mp hd₂
    have hcenter : center d ∈ slice (N + l) z := by
      refine mem_filter.mpr ⟨Hole.box_sub (hN u hu) hbox, ?_⟩
      change u.val 0 - 0 = z
      rw [sub_zero, huz]
    have hdif (v : Site) : v - center d = v - u.val + offset d := by
      dsimp only [center]
      abel
    refine mem_filter.mpr ⟨hcenter, ⟨u, hu, ?_⟩, ?_⟩
    · rw [hdif, sub_self, zero_add]
      exact hbox
    · intro i hi hiz
      rw [hdif]
      exact Hole.box_grow hR (Hole.box_add (ht i hi u hu hiz huz) hbox)
  · intro d _ e _ he
    have h₁ : u.val 1 - d.1 = u.val 1 - e.1 := congrFun he 1
    have h₂ : u.val 2 - d.2 = u.val 2 - e.2 := congrFun he 2
    exact Prod.ext (by omega) (by omega)

theorem sum_touch_confined (ha : z < a.val 0) (hb : b.val 0 ≤ z) (hR : t + l ≤ R) :
    ((↑((2 * l + 1)^2 : ℕ)) : ℝ≥0∞) * sample 1 a b (tight z t ∩ inBox N) ≤
      ∑ c ∈ slice (N + l) z, sample 1 a b (touch c l ∩ confined z c R) := by
  rw [sum_sample, sample, tested, ← ENNReal.tsum_mul_left]
  simp only [ite_mul, one_mul, zero_mul]
  refine tsum_le_tsum fun w => ?_
  by_cases hw : ordinary G 1 a b w = 0
  · simp only [hw, ite_self, mul_zero, le_refl]
  by_cases ht : w.toFinset ∈ tight z t ∩ inBox N
  · rw [ite_eq_left ht]
    obtain ⟨u, hu, huz⟩ := crossing hw ha hb
    apply mul_le_mul_left _ _
    apply Nat.cast_le.mpr
    rw [Finset.filter_congr_decidable (slice (N + l) z)
      (fun c => w.toFinset ∈ touch c l ∩ confined z c R) (fun _ => Classical.propDecidable _)]
    exact center_card ht.2 ht.1 ⟨u, List.mem_toFinset.mpr hu, huz⟩ hR
  · rw [ite_eq_right ht, mul_zero]
    exact zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
