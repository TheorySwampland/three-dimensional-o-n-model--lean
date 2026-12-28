module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Visit

/-! Integrate the quadratic estimate at the first entrance. Testing
the same linear inequality at every possible entrance avoids dividing
by a continuation of zero mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

open MeasureTheory NonGaussian.Bridge
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Graph I E)
  {q : I → ℝ} {a b : I} {A B : I → Prop}

theorem enter_add {F H : I → (I → ℝ) → ℝ≥0∞}
    (hf : ∀ j, Measurable (F j)) (hh : ∀ j, Measurable (H j)) :
    enter G q a A (fun j r => F j r + H j r) = enter G q a A F + enter G q a A H := by
  let T (i : Bool) := if i then F else H
  have ht (i j) : Measurable (T i j) := by
    cases i
    · exact hh j
    · exact hf j
  simpa only [Fintype.sum_bool,T,ite_true,Bool.false_eq_true,ite_false] using
    enter_sum G (q := q) (a := a) (A := A) Finset.univ ht

private theorem linear {x y z s K t : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hK : 0 ≤ K) (hz : 0 ≤ z) (h : x^2 * s ≤ K * y * z) :
    (2*t*s) * x ≤ t^2*s * y + K * z := by
  rcases hy.eq_or_lt with he | he
  · have hx' := le_antisymm (hxy.trans he.ge) hx
    rw [hx',← he,mul_zero,mul_zero,zero_add]
    exact mul_nonneg hK hz
  apply le_of_mul_le_mul_right _ he
  linarith only [mul_nonneg hs (sq_nonneg (x - t*y)), h]

theorem quadratic (hq : 0 ≤ q) (ha : ¬ A a) (h : ∀ i, B i → A i)
    {s K Z : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (hZ : 0 ≤ Z)
    {H : I → (I → ℝ) → ℝ} (hm : ∀ j, Measurable (H j))
    (hn : ∀ j r, 0 ≤ H j r)
    (hjoin : enter G q a A (fun j r => ENNReal.ofReal (H j r)) ≤ ENNReal.ofReal Z)
    (hl : ∀ j r, Entered G q A j r →
      (visit G r j b B).toReal ^ 2 * s ≤ K * response G r j b * H j r) :
    (visit G q a b B).toReal ^ 2 * s ≤ K * (visit G q a b A).toReal * Z := by
  let x := (visit G q a b B).toReal
  let y := (visit G q a b A).toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hy : 0 ≤ y := ENNReal.toReal_nonneg
  have hxy : x ≤ y := ENNReal.toReal_mono (visit_finite G hq) (visit_mono G h)
  change x^2 * s ≤ K * y * Z
  rcases hy.eq_or_lt with he | he
  · rw [le_antisymm (hxy.trans he.ge) hx,← he]
    simp
  let t := x / y
  have ht : 0 ≤ t := div_nonneg hx hy
  have h₁ : 0 ≤ 2*t*s := by positivity
  have h₂ : 0 ≤ t^2*s := by positivity
  let L (j : I) (r : I → ℝ) := ENNReal.ofReal (response G r j b)
  let U (j : I) (r : I → ℝ) := ENNReal.ofReal (H j r)
  have hL (j : I) : Measurable (L j) := (continuous_response G j b).measurable.ennreal_ofReal
  have hU (j : I) : Measurable (U j) := (hm j).ennreal_ofReal
  have hc : ENNReal.ofReal (2*t*s) * visit G q a b B ≤
      ENNReal.ofReal (t^2*s) * visit G q a b A + ENNReal.ofReal K * ENNReal.ofReal Z := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right hjoin _))
    rw [visit_self G (A := A) hq, ← enter_mul G _ hL, ← enter_mul G _ hU,
      ← enter_add G (fun j => (hL j).const_mul (ENNReal.ofReal (t^2*s)))
        (fun j => (hU j).const_mul (ENNReal.ofReal K))]
    refine compare G hq ha h fun j r hr => ?_
    have hr' := response_nonneg G r j b
    have hv : (visit G r j b B).toReal ≤ response G r j b :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (visit_le G hr.nonnegative)).trans_eq
        (ENNReal.toReal_ofReal hr')
    have hlin := ENNReal.ofReal_le_ofReal (linear (t := t) hs hr' ENNReal.toReal_nonneg hv
      hK (hn j r) (hl j r hr))
    rw [ENNReal.ofReal_mul h₁,ENNReal.ofReal_toReal (visit_finite G hr.nonnegative),
      ENNReal.ofReal_add (mul_nonneg h₂ hr') (mul_nonneg hK (hn j r)),
      ENNReal.ofReal_mul h₂,ENNReal.ofReal_mul hK] at hlin
    exact hlin
  have hfin : visit G q a b A ≠ ⊤ := visit_finite G hq
  have hr := ENNReal.toReal_mono (by finiteness) hc
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal h₁, ENNReal.toReal_ofReal h₂,
    ENNReal.toReal_ofReal hK, ENNReal.toReal_ofReal hZ] at hr
  have heq : t*y = x := div_mul_cancel₀ _ he.ne'
  have hw : (2*t*s) * x ≤ t^2*s*y + K*Z := hr
  rw [← heq] at hw ⊢
  linarith only [mul_le_mul_of_nonneg_left hw hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
