module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Turn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-! Turns which pair coordinates with signs, and complex coordinates in which
their links have nonnegative coefficients. This is the charge basis of
continuity/charge-sum.md, lines 37–51. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ+}

/-- An involution of the coordinates with a sign, which vanishes on the
coordinates that are not turned. -/
structure Pairing (N : ℕ+) where
  swap : Fin N → Fin N
  sign : Fin N → ℝ
  involutive : ∀ c, swap (swap c) = c
  values : ∀ c, sign c = 0 ∨ sign c = 1 ∨ sign c = -1
  odd : ∀ c, sign (swap c) = -sign c
  fixed : ∀ c, sign c = 0 → swap c = c

namespace Pairing

variable (p : Pairing N)

theorem sign_cube (c : Fin N) : p.sign c * p.sign c * p.sign c = p.sign c := by
  rcases p.values c with h | h | h <;> rw [h] <;> norm_num

def equiv : Fin N ≃ Fin N := ⟨p.swap, p.swap, p.involutive, p.involutive⟩

/-- The linear map which exchanges paired coordinates. -/
def op : SpinSpace N →L[ℝ] SpinSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun c => p.sign c * x (p.swap c)
      map_add' := fun x y => by
        ext c
        exact mul_add _ _ _
      map_smul' := fun r x => by
        ext c
        exact mul_left_comm _ _ _ }

theorem op_apply (x : SpinSpace N) (c : Fin N) : p.op x c = p.sign c * x (p.swap c) := rfl

theorem inner_eq_sum (x y : SpinSpace N) : ⟪x, y⟫_ℝ = ∑ c, x c * y c := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

def turn : Turn N where
  op := p.op
  skew x y := by
    rw [inner_eq_sum, inner_eq_sum, ← Finset.sum_neg_distrib, ← p.equiv.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    change p.sign (p.swap c) * x (p.swap (p.swap c)) * y (p.swap c) =
      -(x c * (p.sign c * y (p.swap c)))
    rw [p.odd, p.involutive]
    ring
  cube x := by
    ext c
    change p.sign c * (p.sign (p.swap c) * (p.sign (p.swap (p.swap c)) *
      x (p.swap (p.swap (p.swap c))))) = -(p.sign c * x (p.swap c))
    rw [p.odd (p.swap c), p.odd c, p.involutive]
    linear_combination -x (p.swap c) * p.sign_cube c

theorem turn_op (x : SpinSpace N) (c : Fin N) : p.turn.op x c = p.sign c * x (p.swap c) := rfl

/-- The complex coordinate attached to a real one. Paired coordinates give a
complex number and its conjugate. -/
def coordinate (c : Fin N) (x : SpinSpace N) : ℂ :=
  if p.sign c = 0 then (x c : ℂ)
  else if p.sign c = 1 then (x (p.swap c) : ℂ) - Complex.I * (x c : ℂ)
  else (x c : ℂ) + Complex.I * (x (p.swap c) : ℂ)

theorem coordinate_zero {c : Fin N} (h : p.sign c = 0) (x : SpinSpace N) :
    p.coordinate c x = (x c : ℂ) := by rw [coordinate, ite_eq_left h]

theorem coordinate_one {c : Fin N} (h : p.sign c = 1) (x : SpinSpace N) :
    p.coordinate c x = (x (p.swap c) : ℂ) - Complex.I * (x c : ℂ) := by
  rw [coordinate, ite_eq_right (by rw [h]; norm_num), ite_eq_left h]

theorem coordinate_neg {c : Fin N} (h : p.sign c = -1) (x : SpinSpace N) :
    p.coordinate c x = (x c : ℂ) + Complex.I * (x (p.swap c) : ℂ) := by
  rw [coordinate, ite_eq_right (by rw [h]; norm_num), ite_eq_right (by rw [h]; norm_num)]

theorem coordinate_conj (c : Fin N) (x : SpinSpace N) :
    conj (p.coordinate c x) = p.coordinate (p.swap c) x := by
  rcases p.values c with h | h | h
  · rw [p.fixed c h, p.coordinate_zero h, Complex.conj_ofReal]
  · have h' : p.sign (p.swap c) = -1 := by rw [p.odd, h]
    rw [p.coordinate_one h, p.coordinate_neg h', p.involutive]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  · have h' : p.sign (p.swap c) = 1 := by rw [p.odd, h, neg_neg]
    rw [p.coordinate_neg h, p.coordinate_one h', p.involutive]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

theorem continuous_coordinate (c : Fin N) : Continuous (p.coordinate c) := by
  have h (d : Fin N) : Continuous fun x : SpinSpace N => ((x d : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (EuclideanSpace.proj d).continuous
  unfold coordinate
  split_ifs
  · exact h c
  · exact (h _).sub (continuous_const.mul (h _))
  · exact (h _).add (continuous_const.mul (h _))

/-- The coefficient of a pair of coordinates in the link. -/
def weight (t : ℝ) (c : Fin N) : ℝ := (1 - p.sign c^2 / 2) * Real.exp (-(p.sign c * t))

theorem weight_nonneg (t : ℝ) (c : Fin N) : 0 ≤ p.weight t c := by
  refine mul_nonneg ?_ (Real.exp_pos _).le
  rcases p.values c with h | h | h <;> rw [h] <;> norm_num

theorem link_eq_sum (t : ℝ) (x y : SpinSpace N) :
    p.turn.link (t : ℂ) x y =
      ∑ c, (p.weight t c : ℂ) * (p.coordinate (p.swap c) x * p.coordinate c y) := by
  let g (c : Fin N) := (p.weight t c : ℂ) * (p.coordinate (p.swap c) x * p.coordinate c y)
  let h (c : Fin N) : ℂ := (x c : ℂ) * (y c : ℂ) + (Complex.cosh t - 1) *
      (((p.sign c * x (p.swap c) : ℝ) : ℂ) * ((p.sign c * y (p.swap c) : ℝ) : ℂ)) -
      Complex.I * Complex.sinh t * ((x c : ℂ) * ((p.sign c * y (p.swap c) : ℝ) : ℂ))
  have hl : p.turn.link (t : ℂ) x y = ∑ c, h c := by
    rw [Turn.link, inner_eq_sum, inner_eq_sum, inner_eq_sum]
    simp only [turn_op, Complex.ofReal_sum, Complex.ofReal_mul]
    unfold h
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    simp only [Complex.ofReal_mul]
  have hs (f : Fin N → ℂ) : ∑ c, f c = ∑ c, (f c + f (p.swap c)) / 2 := by
    have he : ∑ c, f (p.swap c) = ∑ c, f c := p.equiv.sum_comp f
    rw [← Finset.sum_div, Finset.sum_add_distrib, he]
    ring
  have hc : Complex.cosh (t : ℂ) = ((Real.exp t : ℂ) + (Real.exp (-t) : ℂ)) / 2 := by
    rw [Complex.cosh, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg]
  have hh : Complex.sinh (t : ℂ) = ((Real.exp t : ℂ) - (Real.exp (-t) : ℂ)) / 2 := by
    rw [Complex.sinh, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hl, hs, hs g]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  unfold g h
  rw [p.involutive]
  rcases p.values c with e | e | e
  · have e' := p.fixed c e
    rw [e', weight, e, p.coordinate_zero e, p.coordinate_zero e]
    push_cast
    simp
  · have e' : p.sign (p.swap c) = -1 := by rw [p.odd, e]
    rw [weight, weight, e, e', p.coordinate_one e, p.coordinate_one e, p.coordinate_neg e',
      p.coordinate_neg e', p.involutive, hc, hh, show -(-1 * t) = t by ring,
      show -(1 * t) = -t by ring]
    push_cast
    linear_combination (Complex.exp t * x c * y c / 2 + Complex.exp (-t) * x c * y c / 2) *
      Complex.I_mul_I
  · have e' : p.sign (p.swap c) = 1 := by rw [p.odd, e, neg_neg]
    rw [weight, weight, e, e', p.coordinate_neg e, p.coordinate_neg e, p.coordinate_one e',
      p.coordinate_one e', p.involutive, hc, hh, show -(-1 * t) = t by ring,
      show -(1 * t) = -t by ring]
    push_cast
    linear_combination (Complex.exp t * x (p.swap c) * y (p.swap c) / 2 +
      Complex.exp (-t) * x (p.swap c) * y (p.swap c) / 2) * Complex.I_mul_I

/-- The real vector paired with the sum of all complex coordinates. -/
def source : SpinSpace N := WithLp.toLp 2 fun c => 1 - p.sign c

theorem sum_coordinate (x : SpinSpace N) :
    ∑ c, p.coordinate c x = (⟪p.source, x⟫_ℝ : ℂ) := by
  have hs (f : Fin N → ℂ) : ∑ c, f c = ∑ c, (f c + f (p.swap c)) / 2 := by
    have he : ∑ c, f (p.swap c) = ∑ c, f c := p.equiv.sum_comp f
    rw [← Finset.sum_div, Finset.sum_add_distrib, he]
    ring
  rw [inner_eq_sum, Complex.ofReal_sum, hs, hs fun c => ((p.source c * x c : ℝ) : ℂ)]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  change _ = (((1 - p.sign c) * x c : ℝ) : ℂ) +
    (((1 - p.sign (p.swap c)) * x (p.swap c) : ℝ) : ℂ)
  rcases p.values c with e | e | e
  · have e' := p.fixed c e
    rw [e', e, p.coordinate_zero e]
    push_cast
    ring
  · have e' : p.sign (p.swap c) = -1 := by rw [p.odd, e]
    rw [e, e', p.coordinate_one e, p.coordinate_neg e', p.involutive]
    push_cast
    ring
  · have e' : p.sign (p.swap c) = 1 := by rw [p.odd, e, neg_neg]
    rw [e, e', p.coordinate_neg e, p.coordinate_one e', p.involutive]
    push_cast
    ring

end Pairing

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
