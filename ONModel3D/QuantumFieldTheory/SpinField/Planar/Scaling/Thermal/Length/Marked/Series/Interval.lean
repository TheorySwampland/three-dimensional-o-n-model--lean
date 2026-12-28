module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Block
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Block

/-! A positive fraction of marked indices in a sufficiently long
interval forces a dense subinterval of any prescribed length, with
a full subinterval's worth of room at each end. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series

open IntegerCharge.Growth.History (count sum_count count_le)

private theorem sparse (E : Set ℕ) {γ : ℝ} (hγ : 0 ≤ γ) {k : ℕ} (hk : 0 < k)
    (a b : ℕ) (h : ∀ z : ℕ, a+k ≤ z → z+k ≤ b → (count E z (z+k) : ℝ) < γ*k) :
    (count E a b : ℝ) ≤ γ * (↑(b-a):ℝ) + 2*k := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : a+k+k ≤ b
    · let z := b-k
      have hz : z < b := by unfold z; omega
      have he : z+k = b := by unfold z; omega
      have ha : a+k ≤ z := by unfold z; omega
      have hi := ih z hz (fun i hi hi' => h i hi (hi'.trans hz.le))
      have hf := (h z ha he.le).le
      rw [he] at hf
      rw [← sum_count E (show a ≤ z by omega) hz.le,Nat.cast_add,
        show b-a = z-a+k by omega,Nat.cast_add,mul_add]
      linarith only [hi,hf]
    have hn := (count_le E a b).trans (show b-a ≤ 2*k by omega)
    exact (show (count E a b : ℝ) ≤ 2*k by exact_mod_cast hn).trans
      (le_add_of_nonneg_left (mul_nonneg hγ (Nat.cast_nonneg _)))

theorem segment (E : Set ℕ) {ζ : ℝ} (hz : 0 < ζ) (k : ℕ) :
    ∃ B : ℕ, ∀ a b : ℕ, a+B ≤ b → ζ * (↑(b-a):ℝ) ≤ count E a b →
      ∃ z : ℕ, a+k ≤ z ∧ z+k+k ≤ b ∧ ζ/2 * k ≤ (count E z (z+k):ℝ) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact ⟨0,fun a b h _ => ⟨a,by omega,by omega,by simp⟩⟩
  have hp := half_pos hz
  obtain ⟨N,hN⟩ := exists_nat_gt (3 * (k:ℝ) / (ζ / 2))
  refine ⟨N+k,fun a b hab h => ?_⟩
  by_contra! hn
  have hu := sparse E hp.le hk a (b-k) (fun z hz' hz'' => hn z hz' (by omega))
  have ht : (count E (b-k) b : ℝ) ≤ k := Nat.cast_le.mpr
    ((count_le E (b-k) b).trans (by omega))
  have hm := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show b-k-a ≤ b-a by omega) : (↑(b-k-a):ℝ) ≤ ↑(b-a)) hp.le
  have hv := ((div_lt_iff₀' hp).mp hN).trans_le
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show N ≤ b-a by omega)) hp.le)
  rw [← sum_count E (show a ≤ b-k by omega) (Nat.sub_le _ _),Nat.cast_add] at h
  linarith only [hu,ht,hm,hv,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series
