module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Dyadic

/-! The depths of the ordinary strip at a terminal order, including a zero gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Filter Terminal Finset

/-- Uniform size relations for the first and last dyadic depths. -/
structure Scales (A : ℝ) (R r g W : ℕ) : Prop where
  large : 10 ≤ A
  order : 128 ≤ r
  radius : 1 ≤ R
  first : 1 ≤ g
  le : g ≤ W
  small : 8*W ≤ R
  first_eq : 2 ^ Nat.log 2 g = g
  last_eq : 2 ^ Nat.log 2 W = W
  spread : (W:ℝ)/g ≤ (r:ℝ)^4
  ratio_ge : (r:ℝ)^(A-3) ≤ (R:ℝ)/W
  ratio_le : (R:ℝ)/g ≤ (r:ℝ)^(A+2)
  near : (g:ℝ) ≤ length A R r
  far : 4 * length A R r < 2 * W
  lower : ∀ n : ℕ, gap A R r / 16 ≤ n → n = 0 ∨ g ≤ n
  face : gap A R r = 0 → g = 1

variable {A : ℝ} {R r g W : ℕ}

theorem length_large (hr : 1 ≤ r) (h : (r:ℝ)^A ≤ R) :
    (r:ℝ)^2 ≤ length A R r := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h
    (by positivity : (0:ℝ) ≤ (r:ℝ)^(2-A)))
  rw [← Real.rpow_add (Nat.cast_pos.mpr hr), add_sub_cancel, Real.rpow_two]

theorem length_small (hr : 128 ≤ r) (ha : 10 ≤ A) (R : ℕ) :
    32 * length A R r ≤ R := by
  have hr₁ := cast_one (by omega : 1 ≤ r)
  have hr₀ : (0:ℝ) < r := by linarith
  have h₁ : (32:ℝ) ≤ r := by exact_mod_cast (by omega : 32 ≤ r)
  unfold length
  rw [mul_left_comm]
  refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
  refine (mul_le_mul h₁ (Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith : 2-A ≤ -1))
    (by positivity) hr₀.le).trans_eq ?_
  rw [Real.rpow_neg_one, mul_inv_cancel₀ hr₀.ne']

theorem length_formula (hr : 1 ≤ r) (A : ℝ) (R : ℕ) :
    length A R r = (R:ℝ) * (r:ℝ)^(-(A+1)) * (r:ℝ)^3 := by
  rw [length, mul_assoc, ← Real.rpow_add_natCast (Nat.cast_pos.mpr hr).ne']
  congr 2
  push_cast
  ring

theorem scales (hA : 10 ≤ A) :
    ∀ᶠ r : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → r ≤ lastOrder A R →
      ∃ g W, Scales A R r g W := by
  filter_upwards [eventually_ge_atTop 128, radius_ge (show 0 ≤ A by linarith)]
    with r hr hrR R hR hlast
  have hr₁ : 1 ≤ r := by omega
  have hr₂ := cast_one hr₁
  have hr' : (128:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < r := by linarith
  have hR₀ : (0:ℝ) < R := Nat.cast_pos.mpr hR
  let L := length A R r
  let u := (R:ℝ) * (r:ℝ)^(-(A+1)) / 16
  let g := dyadic u
  let W := dyadic (4 * L)
  have hL : 1 ≤ L := (one_le_pow₀ hr₂).trans (length_large hr₁ (hrR R hR hlast))
  have hu : 0 < u := by unfold u; positivity
  have he : L = 16 * u * (r:ℝ)^3 := by
    unfold L u
    rw [length_formula hr₁]
    ring
  have hgL : (g:ℝ) ≤ L := (dyadic_max u).trans (max_le hL (by
    rw [he]
    linarith [le_mul_of_one_le_right hu.le (one_le_pow₀ hr₂ (n := 3))]))
  have hW := dyadic_le (show 1 ≤ 4 * L by linarith)
  have hW' : 4 * L < 2 * W := dyadic_gt _
  have hg := one_dyadic u
  have hgg : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hWW : 0 < (W:ℝ) := Nat.cast_pos.mpr (one_dyadic _)
  have hu' : u < 2 * (g:ℝ) := dyadic_gt _
  have hu₀ : lastOrder A R ≤ r → u ≤ 1 := by
    intro h
    unfold u
    rw [Real.rpow_neg hr₀.le, ← div_eq_mul_inv]
    linarith [(div_le_one (by positivity : (0:ℝ) < (r:ℝ)^(A+1))).mpr
      (last_ge (by linarith) h)]
  refine ⟨g, W, hA, hr, hR, hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgL, hW', ?_, ?_⟩
  · exact Nat.cast_le (α := ℝ) |>.mp (show (g:ℝ) ≤ W by linarith)
  · have h₁ : 8 * (W:ℝ) ≤ R := by
      change (W:ℝ) ≤ 4 * L at hW
      linarith [show 32 * L ≤ R from length_small hr hA R]
    exact_mod_cast h₁
  · simp [g, dyadic, Nat.log_pow (by decide : 1 < 2)]
  · simp [W, dyadic, Nat.log_pow (by decide : 1 < 2)]
  · rw [div_le_iff₀ hgg]
    change (W:ℝ) ≤ 4 * L at hW
    calc (W:ℝ) ≤ 4 * (16 * u * (r:ℝ)^3) := hW.trans_eq (by rw [he])
      _ ≤ 4 * (16 * (2 * g) * (r:ℝ)^3) := by gcongr
      _ = (128:ℝ) * (r:ℝ)^3 * g := by ring
      _ ≤ r * (r:ℝ)^3 * g := by gcongr
      _ = _ := by ring
  · rw [le_div_iff₀ hWW]
    change (W:ℝ) ≤ 4 * ((R:ℝ) * (r:ℝ)^(2-A)) at hW
    refine (mul_le_mul_of_nonneg_left hW (by positivity : (0:ℝ) ≤ (r:ℝ)^(A-3))).trans ?_
    rw [mul_left_comm _ 4, mul_left_comm _ (R:ℝ), ← Real.rpow_add hr₀,
      show A-3+(2-A) = -1 by ring, Real.rpow_neg_one, mul_left_comm]
    exact mul_le_of_le_one_right hR₀.le (by rw [← div_eq_mul_inv, div_le_one hr₀]; linarith)
  · rw [div_le_iff₀ hgg, show A+2 = A+1+1 by ring, Real.rpow_add_one hr₀.ne']
    unfold u at hu'
    rw [Real.rpow_neg hr₀.le, ← div_eq_mul_inv] at hu'
    have h₀ := (div_lt_iff₀ (by positivity : (0:ℝ) < (r:ℝ)^(A+1))).mp
      (show (R:ℝ) / (r:ℝ)^(A+1) < 32 * g by linarith)
    refine h₀.le.trans ?_
    rw [mul_comm (32 * _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hgg.le)
      (by positivity)
  · intro n hn
    rcases Nat.eq_zero_or_pos n with h | h
    · exact .inl h
    refine .inr (Nat.cast_le (α := ℝ) |>.mp ((dyadic_max u).trans (max_le (cast_one h) ?_)))
    by_cases h' : r < lastOrder A R
    · simpa only [gap, ite_eq_left h'] using hn
    · exact (hu₀ (le_of_not_gt h')).trans (cast_one h)
  · intro hz
    have h : lastOrder A R ≤ r := by
      by_contra! h
      rw [gap, ite_eq_left h] at hz
      exact (by positivity : (0:ℝ) < (R:ℝ) * (r:ℝ)^(-(A+1))).ne hz.symm
    have hg₁ := (dyadic_max u).trans (max_le le_rfl (hu₀ h))
    exact le_antisymm (by exact_mod_cast hg₁) hg

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
