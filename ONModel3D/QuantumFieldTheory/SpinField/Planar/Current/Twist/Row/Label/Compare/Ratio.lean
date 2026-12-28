module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Record

/-! Pair a peak of susceptibility divided by radius with an
earlier charge record. Moving the outer point to a maximizer of the
charge envelope retains the magnetic price on the original peak. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare

open StatisticalMechanics.PhaseDiagram NonGaussian NonGaussian.NearLeg
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)

open Scaling.Collision.Fusion (B)
open Ratio.Mark (width_same)

open Long.Range
open Critical (pointDecayConstant pointDecayConstant_pos)
open Packing (density)

variable {β : Band} {C ρ : ℝ} {i j : ℕ}

private theorem peak_aux (hρ : 2 ≤ ρ) {R r X Y : ℝ} (hX : 0 ≤ X) (hr : 0 < r) (hrR : r ≤ R)
    (he : X / r ≤ Y / R) :
    (r/R)^ρ * (X/r^3) ≤ Y/R^3 := by
  have hR := hr.trans_le hrR
  have h := Real.rpow_le_rpow_of_exponent_ge (div_pos hr hR) ((div_le_one hR).mpr hrR)
    hρ
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
  calc
    _ ≤ (r/R)^2 * (X/r^3) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = X/r / R^2 := by field_simp
    _ ≤ Y/R / R^2 := div_le_div_of_nonneg_right he (by positivity)
    _ = _ := by field_simp

theorem peak (hρ : 2 ≤ ρ) (hp : Weak.Peak β j) (hij : i ≤ j) :
    ((2:ℝ)^i / 2^j)^ρ * axial (XY.freeState β) (2^i) ≤
      pointDecayConstant * density β j := by
  have hν := Active.band β
  have hu := Scaling.Record.Axis.regular_upper hν.regular (one_le_pow₀ one_le_two :
    1 ≤ (2:ℕ)^i)
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ pointDecayConstant_pos.le
  have hs := peak_aux hρ (positive (in_band β.property) (2^i)).le
    (show 0 < (↑(2^i:ℕ):ℝ) by positivity)
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hij)) (hp i hij)
  change ((2:ℝ)^i / 2^j)^ρ * (X β (2^i) / (↑(2^i:ℕ):ℝ)^3) ≤
    X β (2^j) / (↑(2^j:ℕ):ℝ)^3
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two] at hs ⊢
  exact hs

theorem envelope_ratio (hρ : 2 ≤ ρ) (hh : ρ < 3) :
    ∃ D > (0:ℝ), ∀ (β : Band) (i j : ℕ), i ≤ j → Weak.Peak β j →
      let ν := XY.freeState (β:ℝ)
      B ν (2^j) * axial ν (2^i) ≤ D * width ν ρ i * density β j := by
  obtain ⟨Q,hQ,h⟩ := history (zero_le_two.trans hρ) hh (Real.one_le_rpow one_le_two (zero_le_two.trans hρ))
  let D := max Q 1 * pointDecayConstant
  have hp := pointDecayConstant_pos
  refine ⟨D,by unfold D; positivity,?_⟩
  intro β i j hij hj ν
  have hν := Active.band β
  obtain ⟨m,hm,hr,he⟩ := dyadicWeight_witness hν.amplitude_pos ρ j
  have hw := hν.width_pos ρ i
  have hs : B ν (2^j) ≤ ((2:ℝ)^m / 2^j)^ρ * B ν (2^m) :=
    (self_le_dyadicWeight ..).trans_eq he
  refine (mul_le_mul_of_nonneg_right hs (hν.axial_nonneg (2^i))).trans ?_
  have aux (k : ℕ) (hk : k ≤ j) :
      ((2:ℝ)^k / 2^j)^ρ * (max Q 1 * width ν ρ i * axial ν (2^k)) ≤
        D * width ν ρ i * density β j := by
    have ht : ((2:ℝ)^k / 2^j)^ρ * axial ν (2^k) ≤
        pointDecayConstant * density β j := peak hρ hj hk
    refine le_trans (le_of_eq (by ring : _ =
      max Q 1 * width ν ρ i * (((2:ℝ)^k / 2^j)^ρ * axial ν (2^k)))) ?_
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by unfold D; ring)
  rcases le_total i m with hi|hi
  · have hu := h β i m hi (regular_of_record hν.amplitude_pos hν.amplitude_antitone
      (zero_le_two.trans hρ) hr)
    rw [mul_assoc]
    apply le_trans _ (aux m hm)
    exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hw.le) (hν.axial_nonneg _))) (by positivity)
  have ht : ((2:ℝ)^m / 2^j)^ρ * B ν (2^m) ≤
      ((2:ℝ)^i / 2^j)^ρ * width ν ρ i := by
    have hm' := le_dyadicWeight (amplitude ν) ρ hi
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm' (by positivity))
    rw [← mul_assoc,← Real.mul_rpow (by positivity) (by positivity),
      mul_comm ((2:ℝ)^i / 2^j),div_mul_div_cancel₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right ht (hν.axial_nonneg _)).trans ?_
  rw [mul_assoc]
  apply le_trans _ (aux i hij)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hw.le (le_max_right ..)) (hν.axial_nonneg _)) (by positivity)

theorem ratio (hρ : 2 ≤ ρ) (hh : ρ < 3) (hC : 1 ≤ C) :
    ∃ D > (0:ℝ), ∀ (β : Band) (i j : ℕ), j+1 ≤ i → Weak.Peak β i →
      let ν := XY.freeState (β:ℝ)
      Charge.Regular (B ν) (-ρ) C (2^(j+1)) →
      B ν (2^i) * axial ν (2^j) ≤ D * B ν (2^(j+1)) * density β i := by
  obtain ⟨D,hD,h⟩ := envelope_ratio hρ hh
  have hC' := zero_lt_one.trans_le hC
  refine ⟨D * (2:ℝ)^ρ * C,by positivity,?_⟩
  intro β i j hi hp ν hr
  have he := dyadicWeight_scale (amplitude ν) ρ (Nat.le_succ j)
  rw [pow_succ,mul_div_cancel_left₀ _ (by positivity)] at he
  have ht : width ν ρ j ≤ (2:ℝ)^ρ * (C * B ν (2^(j+1))) :=
    he.trans (mul_le_mul_of_nonneg_left (width_same hr) (by positivity))
  exact (h β j i (by omega) hp).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hD.le)
      (Packing.density_pos (in_band β.property) i).le).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare
