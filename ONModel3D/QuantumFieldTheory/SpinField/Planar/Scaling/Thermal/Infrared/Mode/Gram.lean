module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Moment

/-! The reflected covariance controls two exterior readings, a bounded
angle and the tail of the prescribed magnetic dipole. Only these two
families enter the determinant argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Trim (clip clip_error excess)

variable {L : ℕ → Row} {R : Row} {G : ℝ → ℝ} {H A : Dipole}
  {B x δ T : ℝ} {k : ℕ} {Y : Observable}

def angle (R : Row) (x : ℝ) (Y : Observable) : Prop :=
  DependsOn Y (R.boundary (64*x) : Set Site) ∧ ∀ σ, |Y σ| ≤ 1

def tail (R : Row) (G : ℝ → ℝ) (A : Dipole) (x T : ℝ) : Observable :=
  R.test G A x - clipped T (R.test G A x)

/-- A fixed-ratio determinant of the reflected pair and the exterior
reading. No long-range exponent occurs in this condition. -/
def Square (R : Row) (G : ℝ → ℝ) (H A : Dipole) (B x : ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  0 ≤ B * covariance R.field G H A x (2^(k+k)*x) + δ ∧
  ∀ Y : Observable, (angle R (2^k*x) Y ∨ ∃ T > (0:ℝ), Y = tail R G A (2^k*x) T) →
    (pairing R.state (R.probe G H x) Y)^2 ≤
      (B * covariance R.field G H A x (2^(k+k)*x) + δ) * pairing R.state Y Y

def Reflection (L : ℕ → Row) (G : ℝ → ℝ) (H A : Dipole) (B : ℝ) : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ x in atTop, ∀ᶠ a in atTop, Square (L a) G H A B x k δ

theorem Square.angle (h : Square R G H A B x k δ) (hy : angle R (2^k*x) Y) :
    (pairing R.state (R.probe G H x) Y)^2 ≤ B * covariance R.field G H A x (2^(k+k)*x) + δ := by
  refine (h.2 Y (.inl hy)).trans (mul_le_of_le_one_right h.1 ?_)
  have he : (∫ _ : SpinConfiguration 2, (1:ℝ) ∂R.state.toMeasure) = 1 := by simp
  refine (integral_mono (integrable_mul R.state Y Y) (integrable_const (1:ℝ)) ?_).trans_eq he
  intro σ
  change Y σ * Y σ ≤ 1
  rw [← sq, ← sq_abs]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hy.2 σ) 2

theorem Reflection.positive (h : Reflection L G H A B) : Mirror.Positive L G H A B := by
  intro k δ hδ
  filter_upwards [h k δ hδ] with x hx
  filter_upwards [hx] with a ha Y hy hy' c
  have he := ha.angle (Y := Y) ⟨hy,hy'⟩
  nlinarith only [he,sq_nonneg (pairing (L a).state ((L a).probe G H x) Y - c)]

private theorem tail_sq (hT : 0 < T) (a : ℝ) :
    (a - clip T a) * (a - clip T a) ≤ a^4 / T^2 := by
  rw [← sq, ← sq_abs, clip_error hT.le]
  by_cases ha : T < |a|
  · rw [excess, ite_eq_left ha, mul_one, mul_one, le_div_iff₀ (sq_pos_of_pos hT), ← mul_pow]
    have hu : (|a|-T)*T ≤ a^2 := by
      nlinarith only [sq_abs a, sq_nonneg (|a|-T), mul_nonneg (abs_nonneg a) hT.le]
    simpa only [← pow_mul, Nat.reduceMul] using
      pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr ha.le) hT.le) hu 2
  rw [excess, ite_eq_right ha, mul_zero, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]
  positivity

theorem Square.tail_le (h : Square R G H A B x k δ) (hT : 0 < T)
    {J : ℝ} (hj : (∫ σ, (R.test G A (2^k*x) σ)^4 ∂R.state.toMeasure) ≤ J) :
    (pairing R.state (R.probe G H x) (tail R G A (2^k*x) T))^2 ≤
      (B * covariance R.field G H A x (2^(k+k)*x) + δ) * (J/T^2) := by
  refine (h.2 _ (.inr ⟨T,hT,rfl⟩)).trans (mul_le_mul_of_nonneg_left ?_ h.1)
  refine le_trans ?_ (div_le_div_of_nonneg_right hj (sq_nonneg T))
  rw [← integral_div]
  exact integral_mono (integrable_mul R.state _ _)
    ((((R.test G A (2^k*x)).continuous.pow 4).div_const _).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (fun σ => tail_sq hT _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
