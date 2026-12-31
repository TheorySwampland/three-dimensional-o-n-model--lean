module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Bound

/-! Two independent estimates for one smoothed difference.
First moments of high differences pay for the residual. Higher moments
of the original reading control the smoothed expression by telescoping. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth

open QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement (step step_mem add_mem origin_mem)
open QuantumFieldTheory.SpinField.Critical (Cut.box_subset)
open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {q : Seminorm ℝ E} {r m h : ℕ} {I : List (Fin 3)}
  {F : Table E} {A : ℝ}

omit [Module ℝ E] in
theorem mixed_append (I J : List (Fin 3)) (F : Table E) :
    mixed (I ++ J) F = mixed I (mixed J F) := by
  induction I with
  | nil => rfl
  | cons i I ih => rw [List.cons_append, mixed, ih, mixed]

theorem remainder_bound (hh : 0 < h)
    (hf : ∀ J : List (Fin 3), J.length = m →
      Bound q (r+m*(h*I.length)) (mixed J F) A) :
    Bound q r (remainder h I m F) (((I.length:ℝ)*h)^m * A) := by
  induction m generalizing r F with
  | zero =>
    simpa only [remainder, mixed, zero_mul, add_zero, pow_zero, one_mul] using hf [] rfl
  | succ m ih =>
    rw [remainder, pow_succ', mul_assoc]
    refine average_error hh fun i => ?_
    rw [← remainder_delta]
    refine ih fun J hJ => ?_
    have hs := hf (J ++ [i]) (by simp [hJ])
    rw [mixed_append, Nat.succ_mul, add_comm (m*(h*I.length)), ← add_assoc] at hs
    exact hs

theorem mixed_error (hh : 0 < h)
    (hf : ∀ J : List (Fin 3), J.length = m + I.length →
      Bound q (r+m*(h*I.length)) (mixed J F) A) :
    Bound q r (mixed I F - smooth h I m (mixed I F)) (((I.length:ℝ)*h)^m * A) := by
  rw [smooth, sub_sub_cancel]
  refine remainder_bound hh fun J hJ => ?_
  rw [← mixed_append]
  exact hf (J ++ I) (by simp [hJ])

theorem average_mixed (hh : 0 < h) (hf : Bound q (r+h*I.length) F A) :
    Bound q r (average h I (mixed I F)) ((2 / (h:ℝ))^I.length * A) := by
  induction I generalizing r with
  | nil =>
    simpa only [List.length_nil, mul_zero, add_zero, average, mixed, pow_zero, one_mul] using hf
  | cons i I ih =>
    rw [List.length_cons, Nat.mul_succ, add_comm (h*I.length), ← add_assoc] at hf
    have ht := ih hf
    intro x hx
    rw [mixed, average, average_delta, mean_axis, map_smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (h : ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left ((map_sub_le_add q _ _).trans
      (add_le_add (ht _ (add_mem hx (axis_mem i h)))
        (ht _ (Cut.box_subset (Nat.le_add_right ..) hx)))) (by positivity)).trans_eq ?_
    rw [List.length_cons, pow_succ]
    ring

theorem smooth_bound (hh : 0 < h) (ha : 0 ≤ A)
    (hf : Bound q (r+m*(h*I.length)) (average h I F) A) :
    Bound q r (smooth h I m F) ((3:ℝ)^m * A) := by
  induction m generalizing r with
  | zero =>
    intro x _
    simpa only [smooth, remainder, sub_self, Pi.zero_apply, map_zero, pow_zero, one_mul] using ha
  | succ m ih =>
    rw [Nat.succ_mul, add_comm (m*(h*I.length)), ← add_assoc] at hf
    have ht := ih hf
    have hs := Bound.average (I := I) hh ht
    have h₀ := hf.mono ((Nat.le_add_right r _).trans (Nat.le_add_right ..)) le_rfl
    rw [smooth_succ]
    refine (h₀.add ((ht.mono (Nat.le_add_right ..) le_rfl).sub hs)).mono le_rfl ?_
    rw [pow_succ]
    have hle : A ≤ (3:ℝ)^m * A := le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num))
    linarith only [hle]

theorem smooth_mixed (hh : 0 < h) (ha : 0 ≤ A)
    (hf : Bound q (r+(m+1)*(h*I.length)) F A) :
    Bound q r (smooth h I m (mixed I F)) ((3:ℝ)^m * ((2 / (h:ℝ))^I.length * A)) := by
  refine smooth_bound hh (by positivity) (average_mixed hh ?_)
  rw [Nat.succ_mul, ← add_assoc] at hf
  exact hf

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth
end
