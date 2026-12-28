module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Witness

/-! A superlinear history for the ordinary box sum gives the
one-mark bound at all separated endpoints. Choose a slightly
smaller slope so that an exact mass record is never far away. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Threshold Qualification Budget Long.Range
open IntegerCharge.Growth.History (State)

variable {ν : State} {p q A ρ : ℝ}

theorem close_record (hν : IsFreeBoundaryState betaChi ν) (hp : q < p) (hA : 0 < A)
    (hg : ∀ R, Charge.Regular (boxSum ν) p A R) :
    ∃ L : ℕ, ∀ j, ∃ i ≤ j, j ≤ i + L ∧ IsRecord (dyadicLog (boxSum ν)) q i := by
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.logb 2 A / (p-q))
  refine ⟨L,fun j => ?_⟩
  obtain ⟨i,_,hi,hr,hm⟩ := (record_zero (dyadicLog (boxSum ν)) q).select (Nat.zero_le j)
  have hh := regular_log (ρ := -p) (boxSum_pos hν) hA
    (show Charge.Regular (boxSum ν) (- -p) A (2^j) by rw [neg_neg]; exact hg _) hi
  have he : (j:ℝ) ≤ i + (L:ℝ) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
    linarith only [hh,hm,(div_lt_iff₀ (sub_pos.mpr hp)).mp hL]
  exact ⟨i,hi,by exact_mod_cast he,hr⟩

private theorem previous {i : ℕ} (h : Charge.Regular (amplitude ν) (-ρ) A (2^(i+1))) :
    amplitude ν (2^i) ≤ A * ((1 / 2 : ℝ)^(-ρ)) * amplitude ν (2^(i+1)) := by
  have hs := h (2^i) (one_le_pow₀ one_le_two) (Nat.pow_le_pow_right (by decide) (by omega))
  have he : (2:ℝ)^i / 2^(i+1) = 1/2 := by
    rw [pow_succ,← div_div,div_self (by positivity)]
  rwa [Nat.cast_pow,Nat.cast_two,Nat.cast_pow,Nat.cast_two,he] at hs

theorem amplitude_near (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A) (ρ : ℝ) (D : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ i j : ℕ, j ≤ i + D →
      Charge.Regular (amplitude ν) (-ρ) A (2^i) →
      amplitude ν (2^i) ≤ B * amplitude ν (2^j) := by
  obtain ⟨c,hc,h⟩ := propagate_lower (fun n => (amplitude_pos hν n).le)
    (amplitude_antitone hν) (amplitude_logConvex hν) (a := 1) zero_lt_one
    (b := A * ((1/2:ℝ)^(-ρ))) (by positivity) (2^(D+1))
  let B := max (1/c) (amplitude ν 1 / amplitude ν (2^D))
  have hb : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left ..)
  refine ⟨B,hb,fun i j hj hi => ?_⟩
  cases i with
  | zero =>
    rw [pow_zero]
    refine (div_le_iff₀ (amplitude_pos hν (2^D))).mp (le_max_right (1/c) _) |>.trans ?_
    exact mul_le_mul_of_nonneg_left (amplitude_antitone hν
      (Nat.pow_le_pow_right (by decide) (by omega))) hb.le
  | succ i =>
    have hh := h (2^i) _ (amplitude_pos hν _) (previous hi) (by rw [one_mul,pow_succ'])
    have he : c * amplitude ν (2^(i+1)) ≤ amplitude ν (2^j) :=
      hh.trans (amplitude_antitone hν (by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (amplitude_pos hν _).le)
    rw [one_div,le_inv_mul_iff₀ hc]
    exact he

theorem width_near (hν : IsFreeBoundaryState betaChi ν) (hq : 1 < q) (hρ : 0 ≤ ρ)
    (hρ' : ρ < 3) (hgap : 4 - q < ρ) (D : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ i j : ℕ, j ≤ i + D → IsRecord (dyadicLog (boxSum ν)) q i →
      NearLeg.width ν ρ i ≤ B * amplitude ν (2^j) := by
  obtain ⟨C,hC,hc⟩ := IntegerCharge.Growth.History.regular hν hq hρ hρ' hgap
  have hp := zero_lt_one.trans_le hC
  obtain ⟨B,hB,hb⟩ := amplitude_near hν hp ρ D
  refine ⟨C*B,mul_pos hp hB,fun i j hj hi => ?_⟩
  have hr := hc i hi
  rw [mul_assoc]
  exact (dyadicWeight_le_weight _ _ _).trans (((regular_iff_weight (by positivity)).mp hr).trans
    (mul_le_mul_of_nonneg_left (hb i j hj hr) hp.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
