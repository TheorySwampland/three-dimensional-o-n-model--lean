module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Sobolev
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Mean
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Holder
import Mathlib.Analysis.MeanInequalitiesPow

/-! The second moment on a cube between the first moment and the slopes, and the
bound of the maximum by the second moment and the energy without a power of
the side, continuity/scalar-variance/shell.md sections 2 and 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {a x : Site} {n : ℕ} {Q : Finset Site} {p r : ℝ}

theorem mean_interpolate (hQ : Q.Nonempty) (u : Site → ℝ) (hr : 2 < r) :
    mean Q (fun x => u x ^ 2) ≤ mean Q (fun x => |u x|) ^ ((r-2)/(r-1)) *
      mean Q (fun x => |u x| ^ r) ^ (1/(r-1)) := by
  have hc : (0:ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have h₁ : 0 < r - 1 := by linarith
  rw [mean, mean, mean, Real.div_rpow (Finset.sum_nonneg fun _ _ => abs_nonneg _) hc.le,
    Real.div_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hc.le,
    div_mul_div_comm, ← Real.rpow_add hc, show (r-2)/(r-1) + 1/(r-1) = 1 by field_simp; ring,
    Real.rpow_one]
  exact div_le_div_of_nonneg_right (interpolate Q u hr) hc.le

private theorem power_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 1 ≤ r) :
    (s+t)^r ≤ 2^(r-1) * (s^r + t^r) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (f := ![s,t]) Finset.univ hr
    fun i _ => by fin_cases i <;> assumption
  simpa using h

/-- The square is controlled by the first moment, with a small power of the
first moment left on the slopes. Here `r = 3p/(3-p)` is above two. -/
theorem square_split (hp : 6/5 < p) (hp' : p < 3) (hn : 0 < n) (u : Site → ℝ) :
    let r := 3*p/(3-p)
    let M := mean (cube a n) fun x => |u x|
    let g := sobolevConst p * (n * ((∑ e ∈ bondsIn (cube a n), slope u e ^ p) / (n:ℝ)^3) ^ (1/p))
    mean (cube a n) (fun x => u x ^ 2) ≤ 2 * (M^2 + M^((r-2)/(r-1)) * (g^2)^(r/(2*(r-1)))) := by
  intro r M g
  have h₃ : 0 < 3 - p := by linarith
  have hr : 2 < r := (lt_div_iff₀ h₃).mpr (by linarith)
  have h₁ : 0 < r - 1 := by linarith
  have hQ := cube_nonempty a hn
  have hE : 0 ≤ ∑ e ∈ bondsIn (cube a n), slope u e ^ p :=
    Finset.sum_nonneg fun e _ => Real.rpow_nonneg (slope_nonneg u e) _
  have hM : 0 ≤ M := mean_nonneg fun x _ => abs_nonneg _
  have hg : 0 ≤ g := mul_nonneg (sobolevConst_pos (by linarith) hp').le
    (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (div_nonneg hE (by positivity)) _))
  let m := mean (cube a n) u
  let V := mean (cube a n) fun x => |u x - m| ^ r
  have hV : 0 ≤ V := mean_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _
  have hVg : V ≤ g ^ r := by
    have h : V ^ ((3-p)/(3*p)) ≤ g := sobolev_mean (by linarith) hp' hn u
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hV _) h (z := r) (by linarith)
    rwa [← Real.rpow_mul hV, ← (sobolev_exponent (by linarith) hp').1,
      inv_mul_cancel₀ (show r ≠ 0 by linarith), Real.rpow_one] at h
  have hU : mean (cube a n) (fun x => |u x| ^ r) ≤ 2^(r-1) * (g^r + M^r) := by
    calc _ ≤ mean (cube a n) fun x => 2^(r-1) * (|u x - m| ^ r + M ^ r) := mean_mono fun x _ => by
          refine le_trans (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith))
            (power_add (abs_nonneg (u x - m)) hM (by linarith))
          have := abs_add_le (u x - m) m
          rw [sub_add_cancel] at this
          exact this.trans (add_le_add_right (abs_mean_le _ u) _)
      _ ≤ _ := by
          rw [mean_const_mul, mean_add, mean_const hQ]
          exact mul_le_mul_of_nonneg_left (add_le_add_left hVg _) (by positivity)
  have hU' : mean (cube a n) (fun x => |u x| ^ r) ^ (1/(r-1)) ≤
      2 * (g^(r/(r-1)) + M^(r/(r-1))) := by
    refine (Real.rpow_le_rpow (mean_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _) hU
      (one_div_pos.mpr h₁).le).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel h₁.ne', Real.rpow_one]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) (one_div_pos.mpr h₁).le
      ((div_le_one h₁).mpr (by linarith))).trans_eq ?_
    rw [← Real.rpow_mul hg, ← Real.rpow_mul hM, mul_one_div]
  have hMM : M^((r-2)/(r-1)) * M^(r/(r-1)) = M^2 := by
    have h : (r-2)/(r-1) + r/(r-1) = (2:ℕ) := by push_cast; field_simp; ring
    rw [← Real.rpow_add' hM (by rw [h]; norm_num), h, Real.rpow_natCast]
  have hgg : (g^2)^(r/(2*(r-1))) = g^(r/(r-1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg]
    congr 1
    push_cast
    field_simp
  refine (mean_interpolate hQ u hr).trans ((mul_le_mul_of_nonneg_left hU'
    (Real.rpow_nonneg hM _)).trans_eq ?_)
  rw [hgg, ← hMM]
  ring

/-- The maximum over a cube. The energy enters without a power of the side. -/
theorem square_le (hn : 0 < n) (hx : x ∈ cube a n) (u : Site → ℝ) :
    u x ^ 2 ≤ 2 * mean (cube a n) (fun x => u x ^ 2) +
      1458 * ∑ e ∈ bondsIn (cube a n), slope u e ^ 2 := by
  have h : |u x - mean (cube a n) u| ≤ 27 * √(∑ e ∈ bondsIn (cube a n), slope u e ^ 2) := by
    refine le_trans ?_ (sobolev_six (a := a) hn u)
    have := Real.rpow_le_rpow (by positivity) (Finset.single_le_sum
      (f := fun x => |u x - mean (cube a n) u| ^ 6) (fun _ _ => by positivity) hx)
      (by norm_num : (0:ℝ) ≤ 1/6)
    refine le_trans (le_of_eq ?_) this
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hE : 0 ≤ ∑ e ∈ bondsIn (cube a n), slope u e ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hE] at h₂
  have h₁ := mean_square_le (cube a n) u
  nlinarith [sq_nonneg (u x - 2 * mean (cube a n) u)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
