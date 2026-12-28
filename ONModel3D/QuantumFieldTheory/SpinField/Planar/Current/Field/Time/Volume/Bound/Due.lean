module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Fare

/-! The three charges on a panel, expressed in the same time unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Relative (duration)


def tariff (m : ℕ) (F L J : ℝ) : ℝ :=
  1 + ((m:ℝ)+2)^2 * F * L + 343 * J

theorem tariff_pos (m : ℕ) {F L J : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L) (hJ : 0 ≤ J) :
    0 < tariff m F L J := by
  unfold tariff
  positivity

variable {S : Arrival} {ρ A F ε Y L J Q part : ℝ} {N k m b R : ℕ}

theorem Ready.due_le (h : Ready S ρ A F N k) (hb : b ≤ k) (hs : R ≤ 2^b)
    (hε : 0 < ε) (hy : ε ≤ Y)
    (hl : ((2:ℝ)^k/2^b)^(3/(N:ℝ)) * duration model ρ b ≤ L * Y)
    (hQ : 0 ≤ Q) (hp : part ≤ Q * S.row k)
    (hj : (ε^(m+1))⁻¹ * (cells k * Q) ≤ J * Y) :
    ∃ H, Local S.q (window k) S.P R H ∧
      due m ε (row S (window k)) (paidClock S (window k) H) (window k).card part ≤
        tariff m F L J * Y * S.row k := by
  obtain ⟨H,hH,hh⟩ := h.moment.near b hb
  refine ⟨H,⟨hH.smooth,hH.nonneg,fun r hr hu n hn => hH.cover r hr hu n (hn.trans hs)⟩,?_⟩
  have hr := row_nonneg S k
  have hF := zero_le_one.trans h.positive
  have hn : paidClock S (window k) H ≤ F * (L * Y) * S.row k := by
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ hr)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hF
  have hf : (ε^(m+1))⁻¹ * ((window k).card * part) ≤ 343 * (J * Y) * S.row k := by
    calc
      _ ≤ (ε^(m+1))⁻¹ * (343 * cells k * (Q * S.row k)) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hp (by positivity)).trans
          (mul_le_mul_of_nonneg_right (card_window k) (by positivity))) (by positivity)
      _ = 343 * ((ε^(m+1))⁻¹ * (cells k * Q)) * S.row k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num)) hr
  have he : ε * row S (window k) ≤ Y * S.row k :=
    (mul_le_mul_of_nonneg_left h.row_le hε.le).trans (mul_le_mul_of_nonneg_right hy hr)
  unfold due tariff
  exact (add_le_add (add_le_add he
    (mul_le_mul_of_nonneg_left hn (sq_nonneg ((m:ℝ)+2)))) hf).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
