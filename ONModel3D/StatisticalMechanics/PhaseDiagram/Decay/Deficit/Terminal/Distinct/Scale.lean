module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Room

/-! Choosing the interpolation length from the depth. A fixed polynomial in the order pays for the marked interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset

variable {s w A : ℝ} {R r Q d D n : ℕ} {p : ℤ}

/-- The number of square-node dilations at a given depth. -/
def copies (d r n : ℕ) : ℕ := d / r^(n+2)

theorem copies_lower (h : Region s w A R r p) {n : ℕ} :
    (R:ℝ) ≤ (r:ℝ)^(A+(n:ℝ)+4) * (max 1 (copies (depth A R r) r n):ℕ) := by
  let d := depth A R r
  let q := copies d r n
  have hr : (216:ℝ) ≤ r := by exact_mod_cast h.large
  have hr' : (0:ℝ) < r := by linarith
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (depth_one _ _ _)
  have hc : (d:ℝ) ≤ (r:ℝ)^(n+2) * (2*((max 1 q:ℕ):ℝ)) := by
    have h₁ : d < r^(n+2) * (q+1) := Nat.lt_mul_div_succ d (pow_pos h.order _)
    exact_mod_cast h₁.le.trans (Nat.mul_le_mul_left _ (show q+1 ≤ 2*max 1 q by omega))
  have h₀ := (div_le_iff₀ hd).mp (depth_ratio (R := R) (by linarith [h.height] : 0 ≤ A) h.order)
  refine h₀.trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_)
  calc
    _ = 128 * (r:ℝ)^(A+1) * (r:ℝ)^(n+2) * (max 1 q:ℕ) := by ring
    _ ≤ (r:ℝ) * (r:ℝ)^(A+1) * (r:ℝ)^(n+2) * (max 1 q:ℕ) := by
      gcongr
      linarith
    _ = _ := by
      simp only [show A+(n:ℝ)+4 = 1+(A+1)+((n+2:ℕ):ℝ) by push_cast; ring,
        Real.rpow_add hr',Real.rpow_one,Real.rpow_natCast,q,d]

theorem copies_upper (hq : Q = copies d r n) : Q*r^2*r^n ≤ d := by
  rw [hq,copies,show d / r^(n+2)*r^2*r^n=r^(n+2)*(d/r^(n+2)) by rw [pow_add]; ring]
  exact Nat.mul_div_le d _

theorem copies_large (hr : 1 ≤ r) (hq : 1 ≤ copies d r n) : r ≤ d := by
  have h₁ := (Nat.le_div_iff_mul_le (pow_pos hr (n+2))).mp hq
  rw [one_mul] at h₁
  exact (Nat.le_self_pow (by omega : n+2 ≠ 0) _).trans h₁

theorem normalize {E : ℝ} (hd : 1 ≤ d) (h : D*r^n ≤ d)
    (he : E ≤ ((r:ℝ)^n / d)^r) : (D:ℝ)^r*E ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_pow,← mul_div_assoc]
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity : (0:ℝ) < d)).mpr
    (by exact_mod_cast h))

theorem pay (h : Region s w A R r p) {u B L : ℝ} (hu : 0 ≤ u)
    (hb : 0 ≤ B)
    (hl : (↑(max 1 (copies (depth A R r) r n)):ℝ)*L^2 ≤ 16*(r:ℝ)^2*(u*R)*B^2) :
    L ≤ B * (r:ℝ)^(A+(n:ℝ)+6) * Real.sqrt u := by
  let q := max 1 (copies (depth A R r) r n)
  let J := (r:ℝ)^(A+(n:ℝ)+4)
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (show 1 ≤ q from le_max_left _ _)
  have hj : 1 ≤ J := Real.one_le_rpow h.order' (by linarith [h.height,Nat.cast_nonneg (α := ℝ) n])
  have hr : (216:ℝ) ≤ r := by exact_mod_cast h.large
  have he : (r:ℝ)^(A+(n:ℝ)+6) = J * (r:ℝ)^2 := by
    rw [show A+(n:ℝ)+6=A+n+4+(2:ℕ) by push_cast; ring,Real.rpow_add (by linarith :
      (0:ℝ) < r),Real.rpow_natCast]
  have ha : 16*(r:ℝ)^2*J ≤ (J * (r:ℝ)^2)^2 := by
    calc
      _ ≤ (r:ℝ)^2 * (r:ℝ)^2 * J^2 := by
        have h₁ : (16:ℝ) ≤ (r:ℝ)^2 := by nlinarith
        have h₂ : J ≤ J^2 := by nlinarith
        gcongr
      _ = _ := by ring
  refine le_of_sq_le_sq ?_ (by positivity)
  apply le_of_mul_le_mul_left _ hq
  rw [he,mul_pow,Real.sq_sqrt hu]
  refine hl.trans ?_
  calc
    _ ≤ 16*(r:ℝ)^2 * (u*(J*q)) * B^2 := by
      gcongr
      exact copies_lower h
    _ = (16*(r:ℝ)^2*J) * (u*q*B^2) := by ring
    _ ≤ (J * (r:ℝ)^2)^2 * (u*q*B^2) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end
