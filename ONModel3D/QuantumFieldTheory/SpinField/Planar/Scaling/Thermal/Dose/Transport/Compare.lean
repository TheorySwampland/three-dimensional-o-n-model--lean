module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Deficit

/-! Passing between nearby radii and propagating the two root factors
through the macroscopic cutoff. The magnetic estimate only uses the
one-sided density comparison when the outer radius exceeds R. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest Critical MeasureTheory NonGaussian
open NonGaussian.Threshold (boxDensity_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R m l : ℕ} {a C : ℝ}

theorem Control.compare (h : Control ν a C) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 ≤ a) (hR : 0 < R) (hl : 0 < l) (hm : l ≤ m) (j : ℕ) :
    price ν R l j ≤ C * mark m a l * price ν R m j := by
  have h1 := one_le_mul_of_one_le_of_one_le h.one (mark_one_le ha m l)
  rcases le_total R l with hr | hr
  · have he : price ν R l j = price ν R m j := by
      rw [price,price,spin,spin,hot,hot,min_eq_right hr,min_eq_right (hr.trans hm)]
    rw [he]
    exact le_mul_of_one_le_left (price_pos hν hR (hl.trans_le hm) _).le h1
  have hn := le_min hm hr
  have hn' := hl.trans_le hn
  have hle := mul_le_mul_of_nonneg_left (mark_left ha hn' (min_le_left m R) hl)
    (zero_le_one.trans h.one)
  have hhot : hot ν R l ≤ C * mark m a l * hot ν R m := by
    rw [hot,hot,min_eq_left hr,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((h.heat _ _ hl hn).trans
      (mul_le_mul_of_nonneg_right hle (Unit.p_nonneg _ _))) (Unit.p_nonneg _ _)
  have hspin : spin ν R l ≤ C * mark m a l * spin ν R m := by
    rw [spin,spin,min_eq_left hr,← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (magnet_pos hν hR).le
    apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans h1) (magnet_pos hν hn').le)
    rw [mul_pow,magnet_sq hν hl,magnet_sq hν hn']
    exact (h.field _ _ hl hn).trans (mul_le_mul_of_nonneg_right
      (hle.trans (le_self_pow₀ h1 (by decide : 2 ≠ 0))) (boxDensity_pos hν hn').le)
  simp only [price,signal]
  split_ifs <;> first | exact hhot | exact hspin | simpa only [mul_one] using h1

theorem Control.near (h : Control ν a C) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 ≤ a) (hR : 0 < R) (hl : 0 < l) (hm : l ≤ m)
    {d : ℝ} (hd : 0 < d) (he : d * m ≤ l) (j : ℕ) :
    price ν R l j ≤ C * mark 1 a d * price ν R m j := by
  have hb := mark_transfer (hl.trans_le hm) ha hd (Nat.cast_pos.mpr (hl.trans_le hm)) he
  have h1 : mark m a m = 1 := by
    rw [mark,height,div_self (by have := hl.trans_le hm; positivity),Real.log_one,
      max_self,mul_zero,Real.exp_zero]
  rw [h1,mul_one] at hb
  exact (h.compare hν ha hR hl hm j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (zero_le_one.trans h.one))
    (price_pos hν hR (hl.trans_le hm) _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
