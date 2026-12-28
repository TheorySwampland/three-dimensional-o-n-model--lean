module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Growth

/-! The transverse charge-two susceptibility. The cost of enlarging
the box for the direct term cancels the work in the prefactor. The
duration term is controlled in the whole torus before taking limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine

open NonGaussian Threshold StatisticalMechanics
open IntegerCharge.Growth.History (State)
open Current.Field (magnet magnet_pos work sine harmonic)

variable {ν : State} {δ A : ℝ}

theorem row (hν : IsFreeBoundaryState betaChi ν) (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    (hs : Row.SingleRoot ν) :
    ∃ a : ℝ, 0 < a ∧ ∀ b : ℝ, 0 < b → ∃ R : ℝ, ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      work (2^j) h ≤ 1 → h * magnet h * ∑' x, sine h x ≤ R * harmonic h ^ 2 := by
  obtain ⟨a,D,ha,_,hcut⟩ := Strip.select hν hs
  obtain ⟨e,he,hclock⟩ := squareTime_of_separated hν hδ hA hy hs (Field.separated hν hδ hA hy)
  obtain ⟨G,hG,hgrow⟩ := Field.charge_growth hν hδ hA hy
  refine ⟨min a e,lt_min ha he,fun b hb => ?_⟩
  obtain ⟨B,hB,hvol⟩ := Field.harmonic_volume hν hδ hA hy hb
  obtain ⟨C,_,hc⟩ := hclock b hb
  refine ⟨D * (G * B) + C,fun j h hh hm hm' hw => ?_⟩
  have ht : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  obtain ⟨R,hR,hr,hu⟩ := hcut _ ht h hh
    (hm'.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg _))) hw
  have hf := hc j h hh hm
    (hm'.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg _))) hw
  have hp := (mul_pos hh (magnet_pos hh)).le
  refine ((mul_le_mul_of_nonneg_left hu hp).trans (Strip.window_le hν hh R hf)).trans ?_
  rw [add_mul]
  refine add_le_add ?_ le_rfl
  have hv := (hgrow _ _ ht hR).trans
    (mul_le_mul_of_nonneg_left (hvol j h hh hm) (by positivity))
  refine (mul_le_mul_of_nonneg_left hv hp).trans ?_
  rw [mul_assoc D]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hr
    (by positivity : 0 ≤ G * B * harmonic h ^ 2))
  unfold work
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine
