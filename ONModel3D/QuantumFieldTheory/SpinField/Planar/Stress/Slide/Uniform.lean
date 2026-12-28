module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Gradient

/-!
# Uniform higher differences inside a genuine gap

A difference of stride d uses ratioCost times d layers. Iteration and
the two-plane Cauchy inequality use only the initial reflected squares.
The pointwise bounds of the readings never enter the result.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState translate
  shift incr shift_zero shift_shift shift_sub shift_incr)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i k : Fin 3}
  {h l : ℤ} {X Y : Observable} {d : ℕ} {C : ℝ}

theorem gradient_iterate (hr : IsReflectionPositiveState ν.toMeasure) (hik : i ≠ k)
    (hY : Local (upper i h) Y) (hd : 0 < d) (m : ℕ) :
    pair ν i (h - (ratioCost * (m * d) : ℕ))
      ((incr (Pi.single k (d : ℤ)))^[m] Y) ((incr (Pi.single k (d : ℤ)))^[m] Y) ≤
      ((1 / 16 : ℝ)^m)^2 * pair ν i h Y Y := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hhl : h - (ratioCost * (m*d) : ℕ) ≤ h := sub_le_self _ (by positivity)
    have hZ := (hY.difference (tangential hik d) m).mono
      (show upper i h ⊆ upper i (h - (ratioCost * (m*d) : ℕ)) from fun _ hx => hhl.trans hx)
    have hg := gradient hr hik hZ hd le_rfl (le_refl (ratioCost * d))
    have hr' : (d : ℝ) / (16 * d) = 1 / 16 := by
      have : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
      field_simp
    rw [hr'] at hg
    rw [Function.iterate_succ_apply',
      show h - (ratioCost * ((m+1) * d) : ℕ) =
        h - (ratioCost * (m*d) : ℕ) - (ratioCost * d : ℕ) by push_cast; ring]
    exact hg.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq
      (by rw [pow_succ' (1 / 16 : ℝ) m,mul_pow,← mul_assoc]))

theorem raw_iterate_bound (hr : IsReflectionPositiveState ν.toMeasure) (hik : i ≠ k)
    (hX : Local (lower i l) X) (hY : Local (upper i h) Y)
    (hC : 0 ≤ C) (hx : pair ν i l X X ≤ C) (hy : pair ν i h Y Y ≤ C)
    (m : ℕ) (hd : 0 < d) (hgap : l + (ratioCost * (m*d) : ℕ) ≤ h) :
    |raw ν X ((incr (Pi.single k (d : ℤ)))^[m] Y)| ≤ C * (1 / 16 : ℝ)^m := by
  let q := h - (ratioCost * (m*d) : ℕ)
  have hq : q ≤ h := sub_le_self _ (by positivity)
  have hZ := hY.difference (tangential hik d) m
  have hZ' := hZ.mono (show upper i h ⊆ upper i q from fun _ hx => hq.trans hx)
  have hb := (gradient_iterate hr hik hY hd m).trans
    (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact (pair_sq_le hr (show l ≤ q by exact le_sub_iff_add_le.mpr hgap) hX hZ').trans
    ((mul_le_mul hx hb (hZ.nonneg hr hq) hC).trans_eq (by ring))

/-- Correlation after translating the upper reading along the kth axis. -/
def correlation (ν : ProbabilityMeasure (SpinConfiguration 2)) (k : Fin 3)
    (X Y : Observable) (t : ℕ) : ℝ :=
  raw ν X (shift (Pi.single k (t : ℤ)) Y)

private theorem move_step (k : Fin 3) (d t j : ℕ) :
    j • (Pi.single k (d : ℤ) : Site) + Pi.single k (t : ℤ) =
      Pi.single k ((t + j*d : ℕ) : ℤ) := by
  funext s
  by_cases hs : s = k <;> simp [hs,add_comm]

theorem correlation_bound (hr : IsReflectionPositiveState ν.toMeasure) (hik : i ≠ k)
    (hX : Local (lower i l) X) (hY : Local (upper i h) Y)
    (hC : 0 ≤ C) (hx : pair ν i l X X ≤ C) (hy : pair ν i h Y Y ≤ C)
    (m t : ℕ) (hd : 0 < d) (hgap : l + (ratioCost * (m*d) : ℕ) ≤ h) :
    |(fwdDiff 1)^[m] (fun j => correlation ν k X Y (t + j*d)) 0| ≤
      C * (1 / 16 : ℝ)^m := by
  let a : Site := Pi.single k (d : ℤ)
  let b : Site := Pi.single k (t : ℤ)
  have hb : b i = 0 := tangential hik t
  have he : (fun j => correlation ν k X Y (t + j*d)) =
      (fun j : ℕ => raw ν (shift (j • a) (shift b Y)) X) := by
    funext j
    rw [correlation,raw_comm,shift_shift,move_step]
  rw [he,raw_iterate ν (bounded_shift hY.1 b) hX.1,raw_comm]
  exact raw_iterate_bound hr hik hX (hY.move hb) hC hx
    ((pair_shift hr hY.1 hY.1 h hb).le.trans hy) m hd hgap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
