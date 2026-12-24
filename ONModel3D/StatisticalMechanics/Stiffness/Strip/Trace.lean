module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Trace
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Holder
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Scaled
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The trace inequality on a slab for a function whose gradient is square summable with
weights, at the exponent 3/2, continuity/strip-tail.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {a : Site} {n : ℕ} {u : Site → ℝ} {w : LatticeBond → ℝ}

/-- The normalized gradient norm of order 3/2 is paid by the weighted energy and the third
moment of the weights. -/
theorem scaled_sq_le (hn : 0 < n) (hw : ∀ e, 0 < w e) (u : Site → ℝ) :
    scaled (3/2) a n u ^ 2 ≤ (n:ℝ)⁻¹ * ((∑ e ∈ bondsIn (cube a n), w e ^ 3) / (n:ℝ) ^ 3) ^ (1/3 : ℝ) *
      ∑ e ∈ bondsIn (cube a n), slope u e ^ 2 / w e := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  let B := bondsIn (cube a n)
  let X := ∑ e ∈ B, slope u e ^ 2 / w e
  let Y := ∑ e ∈ B, w e ^ 3
  have hX : 0 ≤ X := Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hw e).le
  have hY : 0 ≤ Y := Finset.sum_nonneg fun e _ => pow_nonneg (hw e).le 3
  have h1 : ∑ e ∈ B, slope u e ^ (3/2 : ℝ) ≤ X ^ (3/4 : ℝ) * Y ^ (1/4 : ℝ) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
      (holder_split (s := B) (f := fun e => slope u e ^ 2 / w e) (g := fun e => w e ^ 3)
        (α := 3/4) (β := 1/4) (by norm_num) (by norm_num) (by norm_num)
        (fun e _ => div_nonneg (sq_nonneg _) (hw e).le) fun e _ => pow_nonneg (hw e).le 3)
    have hs := slope_nonneg u e
    have hw0 := hw e
    rw [Real.div_rpow (sq_nonneg _) hw0.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hs, ← Real.rpow_mul hw0.le]
    have h2 : (0:ℝ) < w e ^ (3/4 : ℝ) := Real.rpow_pos_of_pos hw0 _
    norm_num
    field_simp
  have h0 : 0 ≤ ∑ e ∈ B, slope u e ^ (3/2 : ℝ) :=
    Finset.sum_nonneg fun e _ => Real.rpow_nonneg (slope_nonneg u e) _
  rw [scaled_eq (by norm_num)]
  have h3 : ((∑ e ∈ B, slope u e ^ (3/2 : ℝ)) / (n:ℝ) ^ 3) ^ (1 / (3/2) : ℝ) ≤
      ((X ^ (3/4 : ℝ) * Y ^ (1/4 : ℝ)) / (n:ℝ) ^ 3) ^ (1 / (3/2) : ℝ) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right h1 (by positivity)) (by norm_num)
  have h4 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h3 hn0.le) 2
  refine h4.trans_eq ?_
  have h5 : (((X ^ (3/4 : ℝ) * Y ^ (1/4 : ℝ)) / (n:ℝ) ^ 3) ^ (1 / (3/2) : ℝ)) ^ 2 =
      X * Y ^ (1/3 : ℝ) / (n:ℝ) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hX, ← Real.rpow_mul hY,
      ← Real.rpow_natCast (n:ℝ) 3, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast (n:ℝ) 4]
    norm_num
  rw [mul_pow, h5]
  change _ = (n:ℝ)⁻¹ * (Y / (n:ℝ) ^ 3) ^ (1/3 : ℝ) * X
  rw [Real.div_rpow hY (by positivity), ← Real.rpow_natCast (n:ℝ) 3, ← Real.rpow_mul hn0.le]
  norm_num
  field_simp

/-- The square sum of a function over a slab in a tile where the weights are moderate. -/
theorem tile_trace (hn : 0 < n) {ε b M : ℝ} (hε : 0 ≤ ε) (hb : 0 < b) (hM : 0 ≤ M) {h : Site → ℝ}
    (h0 : ∀ x, h x ∈ Set.Icc (0:ℝ) 1) (h1 : b ≤ mean (cube a n) h) (hw : ∀ e, 0 < w e)
    (h2 : (∑ e ∈ bondsIn (cube a n), w e ^ 3) / (n:ℝ) ^ 3 ≤ M ^ 3) (u : Site → ℝ) (i : Fin 3) (c : ℝ) :
    (∑ x ∈ slab a n i c (ε * n), u x ^ 2) / (n:ℝ) ^ 3 ≤ traceConst (3/2) b * (ε + 1 / n) *
      (mean (cube a n) (fun x => h x * u x) ^ 2 +
        M / n * ∑ e ∈ bondsIn (cube a n), slope u e ^ 2 / w e) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hX : 0 ≤ ∑ e ∈ bondsIn (cube a n), slope u e ^ 2 / w e :=
    Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hw e).le
  have hY : 0 ≤ (∑ e ∈ bondsIn (cube a n), w e ^ 3) / (n:ℝ) ^ 3 :=
    div_nonneg (Finset.sum_nonneg fun e _ => pow_nonneg (hw e).le 3) (by positivity)
  refine (slab_trace (p := 3/2) le_rfl (by norm_num) hn hε hb (fun x _ => (h0 x).1)
    (fun x _ => (h0 x).2) h1 u i c).trans ?_
  have hT : 0 ≤ traceConst (3/2) b := by
    have hS := sobolevConst_pos (p := 3/2) (by norm_num) (by norm_num)
    unfold traceConst
    positivity
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ((scaled_sq_le hn hw u).trans ?_))
    (mul_nonneg hT (by positivity : (0:ℝ) ≤ ε + 1 / n))
  refine mul_le_mul_of_nonneg_right ?_ hX
  rw [show M / (n:ℝ) = (n:ℝ)⁻¹ * M from div_eq_inv_mul _ _]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn0.le)
  refine (Real.rpow_le_rpow hY h2 (by norm_num)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
