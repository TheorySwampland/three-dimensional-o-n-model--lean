module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Bound
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-! The common moment limits the coefficient growth of a growing magnetic
word in precisely the finite radius required for the cut products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open PowerSeries Real

variable {t : Table} {r B : ℝ} {d : ℕ}

private theorem shrink_leg (t : Table) (x : t.Ω) (d : ℕ) (r : ℝ)
    (i : Option t.I) (hi : i ∈ t.legs.insertNone) :
    (∑ j ∈ range d, realNorm (coeff (j+1) (rescale (r^2) (t.source x i)))) ≤
      t.size d r x := by
  have hu : radius realNorm d (r^2) (t.source x i) ≤ t.size d r x := by
    cases i with
    | none => exact t.density_size d r x
    | some i => exact Leg.size_f (t.leg_size _ _ _ (some_mem_insertNone.mp hi))
  apply le_trans _ hu
  rw [radius_eq, sum_range_succ']
  apply le_add_of_le_of_nonneg _ (mul_nonneg (apply_nonneg _ _) (by positivity))
  exact le_of_eq (sum_congr rfl fun j _ => by
    rw [coeff_rescale, realNorm_eq, realNorm_eq, abs_mul, abs_pow, mul_comm])

/-- The per-leg factor in the bound is independent of degree. All the
growth of the positive coefficients is charged through one fixed moment
of the sum of the local sizes. -/
theorem term_bound (h : t.Second B) (hr : 1 ≤ r) (hm : t.moment d r (4*d) ≤ r^2) :
    (r ^ 2) ^ d * |t.term d| ≤ √r * (2*B) ^ (t.legs.card+1) := by
  let f (x : t.Ω) (i : Option t.I) := rescale (r^2) (t.source x i)
  let Z (x : t.Ω) := ∏ i ∈ t.legs.insertNone, (t.baseline x i + 1)
  have hs := t.subword h.one h.actual
  have he := hs.padded h.one t.q_nonneg
  rw [card_insertNone] at he
  have hc (x : t.Ω) (hx : x ∈ t.atoms) :
      (r^2)^d * |coeff d (t.density x * ∏ i ∈ t.legs, (t.leg x i).f)| ≤
        t.size d r x ^ d * Z x := by
    have h₀ (i : Option t.I) (hi : i ∈ t.legs.insertNone) :
        realNorm (coeff 0 (f x i)) ≤ t.baseline x i := by
      unfold f
      rw [coeff_rescale, pow_zero, one_mul]
      exact (t.baseline_eq x hx i).le

    have hprod := coeff_product (N := realNorm) (by simp) t.legs.insertNone (f x)
      (t.baseline x) (t.one_le_size d r x) h₀ (shrink_leg t x d r) (le_refl d)
    simp only [f, ← map_prod, coeff_rescale, realNorm_eq, abs_mul,
      abs_of_nonneg (pow_nonneg (sq_nonneg r) d), prod_insertNone,
      Table.source, Option.elim] at hprod
    simpa only [Z, prod_insertNone] using hprod
  have hp := zero_le_one.trans hr
  have h₂ : ∑ x ∈ t.atoms, t.q x * (t.size d r x ^ d) ^ 2 ≤ (√r)^2 := by
    rw [Real.sq_sqrt hp]
    simpa only [one_mul] using first_moment (Z := fun x => (t.size d r x ^ d)^2) hp
      zero_le_one t.q_nonneg (by simpa only [one_pow] using h.actual.mass)
      (by simpa only [Table.moment, ← pow_mul, show d*2*2 = 4*d by omega] using hm)
  refine le_trans ?_ (cauchy (X := fun x => t.size d r x ^ d) (Y := Z)
    (Real.sqrt_nonneg _) (pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans h.one)) _)
    t.q_nonneg h₂ he)
  unfold Table.term
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg (sq_nonneg _) _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [abs_mul, abs_of_nonneg (t.q_nonneg x hx), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc x hx) (t.q_nonneg x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
