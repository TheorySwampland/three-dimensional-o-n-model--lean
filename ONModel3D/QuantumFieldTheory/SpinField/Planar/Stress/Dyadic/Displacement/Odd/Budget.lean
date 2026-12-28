module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Saving

/-!
# Scale inequalities for the sparse averaging induction
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

variable {A C q M : ℝ} {d b : ℕ}

def bound (A q : ℝ) (r s : ℕ) (M : ℝ) : ℝ :=
  A * ((r : ℝ) / s)^q * M

theorem base_le (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hb : Real.sqrt (2*C) * (b : ℝ)^q ≤ A) (hs : 0 < s)
    (hl : s ≤ b*r) : Real.sqrt (2*C) * M ≤ bound A q r s M := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have h : 1 ≤ (b:ℝ) * ((r:ℝ) / s) := by
    rw [← mul_div_assoc, le_div_iff₀ hs', one_mul]
    exact_mod_cast hl
  have ht := Real.one_le_rpow h hq
  rw [Real.mul_rpow (Nat.cast_nonneg b) (by positivity)] at ht
  unfold bound
  refine mul_le_mul_of_nonneg_right ?_ hM
  calc
    _ ≤ Real.sqrt (2*C) * ((b:ℝ)^q * ((r:ℝ)/s)^q) :=
      le_mul_of_one_le_right (Real.sqrt_nonneg _) ht
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem low_bound (hM : 0 ≤ M)
    (hb : 4*C*count d ^ 2 ≤ A) (r s : ℕ) (q : ℝ) :
    C * ((r:ℝ)/s)^q * level d M ≤ bound A q r s M / 4 := by
  have h : 0 ≤ ((r:ℝ)/s)^q * M := by positivity
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  unfold bound level
  linarith only [mul_le_mul_of_nonneg_right hb h]

theorem quota_bound (A q : ℝ) (r s d : ℕ) (M : ℝ) :
    bound A q (width d*r) s (quota d q M) = bound A q r s M / 4 := by
  have hw : 0 < width d := lt_of_lt_of_le (by decide) (width_ge d)
  have hp : 0 < (width d:ℝ)^q := by positivity
  unfold bound quota
  rw [Nat.cast_mul, mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]
  field_simp

theorem half_bound (hA : 0 ≤ A) (hq : 0 ≤ q) (hM : 0 ≤ M) (hs : 2 ≤ s) (r : ℕ) :
    bound A q r (s/2) M ≤ (3:ℝ)^q * bound A q r s M := by
  have hh : (r:ℝ)/((s/2:ℕ):ℝ) ≤ 3*((r:ℝ)/s) := by
    have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hh' : 0 < ((s/2:ℕ):ℝ) := by exact_mod_cast (show 0 < s/2 by omega)
    rw [← mul_div_assoc, div_le_div_iff₀ hh' hs']
    have hz : (s:ℝ) ≤ 3 * ((s/2:ℕ):ℝ) := by exact_mod_cast (show s ≤ 3*(s/2) by omega)
    exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg r)).trans_eq (by ring)
  have h := Real.rpow_le_rpow (by positivity) hh hq
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)] at h
  unfold bound
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hA) hM).trans_eq (by ring)

theorem error_bound (hA : 0 ≤ A) (hq : 0 ≤ q) (hM : 0 ≤ M) (hs : 2 ≤ s)
    (ht : 4 * (3 * rate * width d) * (3:ℝ)^q ≤ b) (hg : b*r ≤ s) :
    (3 * rate * reach d r / s) * bound A q r (s/2) M ≤ bound A q r s M / 4 := by
  have hP := rate_pos
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  refine (mul_le_mul_of_nonneg_left (half_bound hA hq hM hs r) (by positivity)).trans ?_
  rw [← mul_assoc, div_eq_inv_mul (bound A q r s M) 4]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold bound; positivity)
  have hr : (reach d r:ℝ) ≤ width d * (r:ℝ) := by exact_mod_cast reach_le d r
  have hh : (b:ℝ)*r ≤ s := by exact_mod_cast hg
  rw [div_mul_eq_mul_div, div_le_iff₀ hs', inv_mul_eq_div, le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  have h₁ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_left hr (show 0 ≤ 4 * (3 * rate) * (3:ℝ)^q by positivity)
  linarith only [hh,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd
end
