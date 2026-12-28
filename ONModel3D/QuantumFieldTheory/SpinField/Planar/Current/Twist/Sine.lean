module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Bulk

/-! Estimating the charge-two transverse susceptibility at small box
work. The two moment tests refer to the physical lines in one finite
periodic graph. The inner part of every rooted loop is already covered
by the regularity of the zero-field charge and the neutral comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine

open Filter NonGaussian Threshold
open IntegerCharge.Growth.History (State)
open Current.Field

variable {ν : State} {δ A b D : ℝ}

/-- The exterior estimate uses no time moments. Its cost is the fourth
power of the magnetization, which can be larger than the square of
the second harmonic. -/
theorem row_fourth (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (hb : 0 < b) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      (∀ i : ℕ, 2^i ≤ 2^j → Charge.axial (state h) (2^i) ≤ D * Charge.axial ν (2^i)) →
      work (2^j) h ≤ 1 → h * magnet h * (∑' x, sine h x) ≤ C * magnet h ^ 4 := by
  obtain ⟨K,hK,hi⟩ := interior_sum hν hδ hA hy hb hD
  have hp := Critical.pointDecayConstant_pos
  refine ⟨K + (4 * (Critical.pointDecayConstant / b ^ 2) + 6),by positivity,
    fun j h hh hm hk hw => ?_⟩
  have hu := hi j h hh hm hk
  have hu' := pow_le_pow_left₀ (harmonic_pos hh).le (harmonic_le hh) 2
  rw [← pow_mul] at hu'
  rw [add_mul]
  exact (exterior_sum hν hh (one_le_pow₀ one_le_two) hb hm).trans (add_le_add
    (hu.trans (mul_le_mul (mul_le_of_le_one_right hK.le hw) hu' (sq_nonneg _) hK.le)) le_rfl)

/-- After the finite-volume comparison, the second moment of a field
line and the outer time on a loop are the only path estimates needed.
The latter may depend on the full charge-two susceptibility. -/
theorem row_of_moments (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (hb : 0 < b) (hD : 1 ≤ D)
    (B C : ℝ) (hC : 0 ≤ C) :
    ∃ R : ℝ, ∀ j : ℕ, ∀ h : ℝ, ∀ hh : 0 < h,
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      (∀ i : ℕ, 2^i ≤ 2^j → Charge.axial (state h) (2^i) ≤ D * Charge.axial ν (2^i)) →
      work (2^j) h ≤ 1 →
      (∀ᶠ L in atTop, squareTime L hh.le ≤ B * harmonic h ^ 2) →
      (∀ᶠ L in atTop, outer L hh.le (2^j) ^ 2 ≤
        C * harmonic h ^ 2 * (harmonic h ^ 2 + response L h)) →
      h * magnet h * (∑' x, sine h x) ≤ R * harmonic h ^ 2 := by
  obtain ⟨K,hK,hi⟩ := interior_sum hν hδ hA hy hb hD
  refine ⟨2*K + (2*C+1+B), fun j h hh hm hk hw hf hr => ?_⟩
  have hi' := (hi j h hh hm hk).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le hw) (sq_nonneg _))
  linarith only [hi',row_le hh (2^j) hC hf hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine
