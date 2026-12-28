module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.History

/-! Harmonic calibration at a prescribed magnetization. The upper bound
uses the neutral second charge at just one separation. The lower bound
tests the split pair at a fixed large multiple of the same radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open Scaling.Record.Axis (density_lower density_upper both_of_charge_history)
open Critical (slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)

variable {ν : State} {δ A a B : ℝ}

/-- Reflecting one real field leg turns a bound for the neutral
correlation into an upper estimate for the one-point second harmonic. -/
theorem upper_calibration (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    (ha : 0 < a) (hB : 0 < B)
    (hk : ∀ j : ℕ, ∀ h : ℝ, 0 < h → magnet h = a * Real.sqrt (boxDensity ν (2^j)) →
      Charge.axial (state h) (2^j) ≤ B * Charge.axial ν (2^j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      magnet h = a * Real.sqrt (boxDensity ν (2^j)) →
      harmonic h ≤ C * amplitude ν (2^j) := by
  obtain ⟨η,D,_,hη,_,hD,_,hx,_⟩ :=
    both_of_charge_history hν hδ hA (Filter.Eventually.of_forall hy)
  obtain ⟨c,hc,hg⟩ := density_lower hν (by linarith only [hη] : (1:ℝ) ≤ 3/2+η) hD hx 1
  simp only [one_mul] at hg
  refine ⟨Real.sqrt (4 * a^2 * B / c),by positivity,fun j h hh hm => ?_⟩
  have hs : 0 < (2 : ℕ)^j := by positivity
  have hu := boxDensity_pos hν hs
  have ht := (harmonic_sq hν hh (2^j)).trans
    (mul_le_mul_of_nonneg_left (hk j h hh hm) (by positivity))
  rw [hm,mul_pow,Real.sq_sqrt hu.le] at ht
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (amplitude_pos hν _).le)
  rw [mul_pow,Real.sq_sqrt (by positivity),amplitude,Real.sq_sqrt (Charge.axial_nonneg hν _)]
  apply le_of_mul_le_mul_right _ (mul_pos hc hu)
  refine ((mul_le_mul_of_nonneg_left (hg _ hs) (sq_nonneg _)).trans ht).trans_eq ?_
  field_simp

/-- At a sufficiently distant point the same-sign pair is bounded below
by half the square of the prescribed magnetization. -/
theorem distant_pair (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ r : ℕ, 1 ≤ r → ∀ h : ℝ, 0 < h →
      magnet h = a * Real.sqrt (boxDensity ν r) →
      a^2 / 2 * boxDensity ν r ≤ same h (Pi.single 0 ((L*r : ℕ) : ℤ)) := by
  have hp := pointDecayConstant_pos
  have hq := slidingConstant_pos
  obtain ⟨L,hL⟩ := exists_nat_gt (pointDecayConstant * slidingConstant / (a^2 / 2))
  have hL' : 0 < (L : ℝ) := lt_trans (by positivity) hL
  have hL₁ := Nat.cast_pos.mp hL'
  have hK := (div_le_iff₀ (by positivity : 0 < a^2 / 2)).mp hL.le
  refine ⟨L,hL₁,fun r hr h hh hm => ?_⟩
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hu := boxDensity_pos hν hr
  have hR : r ≤ L*r := Nat.le_mul_of_pos_left r hL₁
  have hg : axial ν (L*r) ≤ a^2 / 2 * boxDensity ν r := by
    have ht := axial_upper hν (hr.trans hR)
    rw [mul_div_assoc] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_left (density_upper hν hr hR) hp.le).trans ?_)
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hu.le
    rw [Nat.cast_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hK hr'.le).trans_eq (by ring)
  refine le_trans ?_ (field_bounds hν hh _).2.2
  rw [hm,mul_pow,Real.sq_sqrt hu.le]
  unfold axial at hg
  linarith only [hg]

/-- The required split estimate involves the actual field two-point
function, with neither inverse magnetization nor continuum input. -/
theorem lower_calibration (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a)
    (hsplit : ∀ L : ℕ, 1 ≤ L → ∃ D : ℝ, 0 < D ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      magnet h = a * Real.sqrt (boxDensity ν (2^j)) →
      same h (Pi.single 0 ((L*2^j : ℕ) : ℤ)) * amplitude ν (2^j) ≤
        D * harmonic h * boxDensity ν (2^j)) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      magnet h = a * Real.sqrt (boxDensity ν (2^j)) →
      c * amplitude ν (2^j) ≤ harmonic h := by
  obtain ⟨L,hL,hl⟩ := distant_pair hν ha
  obtain ⟨D,hD,hd⟩ := hsplit L hL
  refine ⟨a^2 / (2 * D),by positivity,fun j h hh hm => ?_⟩
  have hs : 0 < (2 : ℕ)^j := by positivity
  have hu := boxDensity_pos hν hs
  have ht := (mul_le_mul_of_nonneg_right (hl _ hs h hh hm)
    (amplitude_pos hν _).le).trans (hd j h hh hm)
  apply le_of_mul_le_mul_right _ (mul_pos hD hu)
  exact le_trans (le_of_eq (by field_simp)) (ht.trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
