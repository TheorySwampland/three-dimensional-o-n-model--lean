module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record.Count
import Mathlib.Tactic.Linarith

/-! A terminal marked point splits a finite interval into a prefix
whose cost is paid by the two-charge comparison and a suffix with at
most one mark. The suffix estimate also covers short intervals. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record

open IntegerCharge.Growth.History (count sum_count Pays)

variable {x V : ℕ → ℝ} {E : Set ℕ} {ζ A B L : ℝ} {i k j : ℕ}

private theorem tail (hm : Monotone x) (hζ : 0 < ζ)
    (hq : ∀ s t : ℕ, s ≤ t → (count E s t:ℝ) ≤ ζ * ((t:ℝ)-s) →
      7/4 * ((t:ℝ)-s) ≤ x t - x s + A)
    (hkj : k ≤ j) (hh : count E k j = 1) :
    7/4 * ((j:ℝ)-k) ≤ x j - x k + max A (7/4/ζ) := by
  by_cases he : (count E k j:ℝ) ≤ ζ * ((j:ℝ)-k)
  · exact (hq k j hkj he).trans (add_le_add le_rfl (le_max_left ..))
  rw [hh, Nat.cast_one] at he
  refine le_trans ?_ ((le_max_right A (7/4/ζ)).trans
    (le_add_of_nonneg_left (sub_nonneg.mpr (hm hkj))))
  rw [le_div_iff₀ hζ]
  linarith only [lt_of_not_ge he]

private theorem boost (hζ : 0 < ζ) (hL : 0 < L)
    (hc : (count E i k : ℝ) ≤ ζ/2 * ((k:ℝ)-i) + L * (V k - V i) + L)
    (hi : i ≤ k) (hj : k ≤ j) (hlast : count E k j = 1)
    (hd : ζ * ((j:ℝ)-i) < count E i j) :
    min (1/4) (ζ/4/L) * ((j:ℝ)-i) ≤ (V k - V i)/2 + (L+1)/(2*L) := by
  let c := min (1/4) (ζ/4/L)
  have hf : 2*L*c ≤ ζ/2 := by
    have ht : c*L ≤ ζ/4 := (le_div_iff₀ hL).mp (min_le_right ..)
    linarith only [ht]
  have hcnt := mul_le_mul_of_nonneg_left (show (k:ℝ) - i ≤ (j:ℝ)-i from
    sub_le_sub_right (Nat.cast_le.mpr hj) _) (half_pos hζ).le
  have hy := mul_le_mul_of_nonneg_right hf
    (sub_nonneg.mpr (show (i:ℝ) ≤ j from Nat.cast_le.mpr (hi.trans hj)))
  rw [← sum_count E hi hj, hlast, Nat.cast_add, Nat.cast_one] at hd
  change c * ((j:ℝ)-i) ≤ _
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*L)).mp
  rw [mul_add, mul_div_cancel₀ _ (by positivity : (2:ℝ)*L ≠ 0)]
  linarith only [hy, hcnt, hd, hc]

theorem gain (hm : Monotone x) (hv : Monotone V) (hp : Pays E V) (hζ : 0 < ζ)
    (hq : ∀ s t : ℕ, s ≤ t → (count E s t:ℝ) ≤ ζ * ((t:ℝ)-s) →
      7/4 * ((t:ℝ)-s) ≤ x t - x s + A)
    (ha : ∀ i j : ℕ, i ≤ j → j ∈ E →
      3/2 * ((j:ℝ)-i) + (V j - V i)/2 ≤ x j - x i + B) :
    ∃ η C : ℝ, 0 < η ∧ ∀ i j : ℕ, i ≤ j →
      (3/2+η) * ((j:ℝ)-i) ≤ x j - x i + C := by
  obtain ⟨L,hL,hc⟩ := count_bound hv hp (half_pos hζ)
  let η := min (1/4) (ζ/4/L)
  let C := max A (B + max A (7/4/ζ) + (L+1)/(2*L))
  have he : η ≤ 1/4 := min_le_left ..
  refine ⟨η, C, by unfold η; positivity, fun i j hij => ?_⟩
  have hij' : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (Nat.cast_le.mpr hij)
  rcases le_or_gt (count E i j : ℝ) (ζ * ((j:ℝ)-i)) with h|h
  · have hs := mul_le_mul_of_nonneg_right he hij'
    have hC : A ≤ C := le_max_left ..
    linarith only [hq i j hij h, hs, hC]
  have ht : 0 < count E i j := Nat.cast_pos.mp ((mul_nonneg hζ.le hij').trans_lt h)
  obtain ⟨k, hi, hj, hk, hlast⟩ := last ht
  have hb : η * ((j:ℝ)-i) ≤ (V k - V i)/2 + (L+1)/(2*L) :=
    boost hζ hL (hc i k hi) hi hj.le hlast h
  have hC : B + max A (7/4/ζ) + (L+1)/(2*L) ≤ C := le_max_right ..
  have hk' : (k:ℝ) ≤ j := Nat.cast_le.mpr hj.le
  linarith only [hb, ha i k hi hk, tail hm hζ hq hj.le hlast, hk', hC]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record
