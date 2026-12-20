module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Spread
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The size and inverse-distance energy of a union of at least half the
boxes give the exponent in continuity/scalar-variance/finite.md, lines 59–71. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

variable {r k : ℕ} {S C : Finset Site}

theorem half_cells_le (hC : Separated r C) (hs : S ⊆ C) (hk : k ≤ 2*S.card) :
    k * r^3 ≤ (cells r S).card := by
  have hS : Separated r S := fun _ hi _ hj hij => hC (hs hi) (hs hj) hij
  rw [cells_card hS]
  calc
    _ ≤ 2*S.card * r^3 := Nat.mul_le_mul_right _ hk
    _ = S.card * (2*r^3) := by ring
    _ ≤ S.card * ((2*r+1)^3) := by
      apply Nat.mul_le_mul_left
      refine (Nat.mul_le_mul_right (r^3) (show 2 ≤ 2^3 by decide)).trans ?_
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.le_succ _) _

def badRate : ℝ := 1 + Real.log (2 * (spreadCount:ℝ))

theorem badRate_pos : 0 < badRate := by
  have hc : 1 ≤ (spreadCount:ℝ) := by exact_mod_cast spreadCount_pos
  exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by linarith))

theorem bad_scale {c : ℝ} (hc : 0 < c) :
    ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r ≥ r₀, badRate * spreadEnergy ≤ c * (r:ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (badRate * spreadEnergy / c)
  refine ⟨n + 1, Nat.succ_pos _, fun r hr => ?_⟩
  rw [mul_comm c, ← div_le_iff₀ hc]
  exact hn.le.trans (Nat.cast_le.mpr (Nat.le_of_succ_le hr))

theorem bad_exponent_le {c : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hrc : badRate * spreadEnergy ≤ c * (r:ℝ)) (hk : 0 < k) (U : Finset Site)
    (hu : k * r^3 ≤ U.card)
    (hrow : ∀ u ∈ U, (∑ v ∈ U, (1 + dist u v)⁻¹) ≤ spreadEnergy * (r:ℝ)^2) :
    -c * (U.card:ℝ)^2 / (∑ u ∈ U, ∑ v ∈ U, (1 + dist u v)⁻¹) ≤ -badRate * k := by
  have hne : U.Nonempty := Finset.card_pos.mp ((by positivity : 0 < k*r^3).trans_le hu)
  have he : 0 < ∑ u ∈ U, ∑ v ∈ U, (1 + dist u v)⁻¹ :=
    Finset.sum_pos (fun u _ => Finset.sum_pos (fun v _ => by positivity) hne) hne
  have hsize : (k:ℝ) * r^3 ≤ U.card := by exact_mod_cast hu
  have hbound := Finset.sum_le_card_nsmul _ _ _ hrow
  rw [nsmul_eq_mul] at hbound
  rw [neg_mul, neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ he]
  calc
    _ ≤ badRate * k * (U.card * (spreadEnergy * (r:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg badRate_pos.le (Nat.cast_nonneg _))
    _ = badRate * spreadEnergy * ((k:ℝ) * r^2 * U.card) := by ring
    _ ≤ c * (r:ℝ) * (k * (r:ℝ)^2 * U.card) :=
      mul_le_mul_of_nonneg_right hrc (by positivity)
    _ = c * ((k:ℝ) * r^3) * U.card := by ring
    _ ≤ c * U.card * U.card := by gcongr
    _ = c * (U.card:ℝ)^2 := by ring

theorem badRate_cancel (k : ℕ) :
    (2 * (spreadCount:ℝ))^k * Real.exp (-badRate * k) = Real.exp (-(k:ℝ)) := by
  have hc : 0 < (spreadCount:ℝ) := Nat.cast_pos.mpr spreadCount_pos
  rw [← Real.exp_log (by positivity : 0 < 2 * (spreadCount:ℝ)),
    ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  unfold badRate
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
end
