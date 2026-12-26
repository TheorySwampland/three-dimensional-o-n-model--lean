module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.Product

/-! The cost of replacing an individual cell size by the common depth bound, deficit-mirror.md, L7.2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough

open Finset

variable {B f n g W R k K : ℕ} {ε b s : ℝ} {A : Layout B f} {D : Finset (Tag f n)}

/-- The range of depths and its relation to the radius. -/
structure Scales (g W R : ℕ) (s : ℝ) : Prop where
  g_one : 1 ≤ g
  w_one : 1 ≤ W
  le : W ≤ R
  nonneg : 0 ≤ s
  small : s ≤ 1
  gap : (W:ℝ) * (R/W:ℝ)^(-s) ≤ g

theorem Scales.ratio (h : Scales g W R s) : 1 ≤ (R/W:ℝ) :=
  (one_le_div (by exact_mod_cast h.w_one)).2 (by exact_mod_cast h.le)

theorem Scales.gap_mul (h : Scales g W R s) : (W:ℝ) ≤ g * (R/W:ℝ)^s := by
  have he := h.gap
  have hx := zero_lt_one.trans_le h.ratio
  rwa [Real.rpow_neg hx.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at he

theorem Scales.depth (h : Scales g W R s) {w : ℕ} (hw : g ≤ w) :
    (R/w:ℝ) ≤ (R/W:ℝ)^2 := by
  have hg : 0 < (w:ℝ) := by exact_mod_cast h.g_one.trans hw
  have hW : 0 < (W:ℝ) := by exact_mod_cast h.w_one
  have hu : (R/W:ℝ)^s ≤ R/W := by
    simpa using Real.rpow_le_rpow_of_exponent_le h.ratio h.small
  have hv := h.gap_mul.trans (mul_le_mul (Nat.cast_le.2 hw) hu
    (Real.rpow_nonneg (by positivity) _) hg.le)
  apply (div_le_iff₀ hg).2
  exact le_trans (le_of_eq (div_mul_cancel₀ (R:ℝ) hW.ne').symm)
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring))

/-- A cell is no smaller than the common side times a power of the ratio. -/
theorem Scales.side (hs : Scales g W R s) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (l : Fin B) : (W:ℝ) ≤ (b * A.d l) * (R/W:ℝ)^(s+2*ε) := by
  have hb : 0 ≤ b := zero_le_one.trans h.shift.one_le
  have hw := (h.layers.depth l).1
  have hw' : 0 < (A.w l:ℝ) := by exact_mod_cast hs.g_one.trans hw
  have hr : 0 < (R:ℝ) := by exact_mod_cast hs.w_one.trans hs.le
  have hx := zero_lt_one.trans_le hs.ratio
  have he₁ := h.layers.side_ge l
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at he₁
  have he₂ : (R/A.w l:ℝ)^ε ≤ (R/W:ℝ)^(2*ε) := by
    rw [Real.rpow_mul hx.le, Real.rpow_two]
    exact Real.rpow_le_rpow (by positivity) (hs.depth hw) he
  have h₁ := he₁.trans (mul_le_mul_of_nonneg_left he₂ (by positivity))
  refine hs.gap_mul.trans ((mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hw).trans h₁)
    (by positivity)).trans_eq ?_)
  rw [Real.rpow_add hx]
  ring

theorem Scales.coarse (hs : Scales g W R s) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (l : Fin B) :
    27 * (b^2 / (A.d l:ℝ)^3) * Mixed.volume W ≤ 729 * b^5 * (R/W:ℝ)^(3*s+6*ε) := by
  have hd : 0 < (A.d l:ℝ) := by exact_mod_cast (h.layers.projection h.shift.one_le l).side
  have hx := zero_lt_one.trans_le hs.ratio
  unfold Mixed.volume
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hs.side h he l) 3) (by positivity))
      (by positivity)).trans_eq ?_
  rw [mul_pow (b * _), ← Real.rpow_mul_natCast hx.le,
    show (s + 2 * ε) * ((3:ℕ):ℝ) = 3*s+6*ε by push_cast; ring]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough
end
