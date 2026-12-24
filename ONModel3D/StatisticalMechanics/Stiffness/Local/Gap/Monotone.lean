module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Grid
import NonzeroQFT.SelectionAssociationFinite
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Atoms
import Mathlib.Tactic.Linarith

/-! The chain of small steps preserves increasing functions and the supremum norm
when the weight has increasing differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap

open scoped Classical

variable {V G : Type} [Fintype V] [LinearOrder G] [Fintype G] [SuccOrder G] [PredOrder G]
  {ω : (V → G) → ℝ} {κ : V → ℝ} {ρ : ℝ}

/-- Increasing differences of the logarithm of the weight. -/
def Supermodular (ω : (V → G) → ℝ) : Prop := ∀ x y, ω x + ω y ≤ ω (x ⊓ y) + ω (x ⊔ y)

omit [Fintype V] [Fintype G] [PredOrder G] in
theorem Supermodular.rate_up (h : Supermodular ω) {x y : V → G} (hxy : x ≤ y) {i : V}
    (hi : x i = y i) : rate ω x (up i x) ≤ rate ω y (up i y) := by
  have h1 := h (up i x) y
  have e1 : up i x ⊓ y = x := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [up, hi, Order.le_succ]
    · simpa [up, hj] using hxy j
  have e2 : up i x ⊔ y = up i y := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [up, hi, Order.le_succ]
    · simpa [up, hj] using hxy j
  rw [e1, e2] at h1
  exact Real.exp_le_exp.mpr (by linarith)

omit [Fintype V] [Fintype G] [SuccOrder G] in
theorem Supermodular.rate_down (h : Supermodular ω) {x y : V → G} (hxy : x ≤ y) {i : V}
    (hi : x i = y i) : rate ω y (down i y) ≤ rate ω x (down i x) := by
  have h1 := h x (down i y)
  have e1 : x ⊓ down i y = down i x := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [down, hi, Order.pred_le]
    · simpa [down, hj] using hxy j
  have e2 : x ⊔ down i y = y := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [down, hi, Order.pred_le]
    · simpa [down, hj] using hxy j
  rw [e1, e2] at h1
  exact Real.exp_le_exp.mpr (by linarith)

/-- The rates and step sizes for which the chain is order preserving. -/
structure Small (ω : (V → G) → ℝ) (κ : V → ℝ) (ρ : ℝ) : Prop where
  supermodular : Supermodular ω
  nonneg : ∀ i, 0 ≤ κ i
  upper : ∀ i x, rate ω x (up i x) ≤ ρ
  lower : ∀ i x, rate ω x (down i x) ≤ ρ
  total : (∑ i, κ i) * (2 * ρ) ≤ 1

omit [Fintype V] [LinearOrder G] [Fintype G] [SuccOrder G] [PredOrder G] in
theorem rate_nonneg (x y : V → G) : 0 ≤ rate ω x y := (Real.exp_pos _).le

omit [Fintype G] in
theorem Small.abs_le (h : Small ω κ ρ) {f : (V → G) → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (x : V → G) : |walk ω κ f x| ≤ B := by
  let s := ∑ i, κ i * (rate ω x (up i x) + rate ω x (down i x))
  have hs : s ≤ 1 := by
    refine le_trans ?_ h.total
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by linarith [h.upper i x, h.lower i x]) (h.nonneg i)
  have hr (i : V) : 0 ≤ κ i * rate ω x (up i x) := mul_nonneg (h.nonneg i) (rate_nonneg _ _)
  have hd (i : V) : 0 ≤ κ i * rate ω x (down i x) := mul_nonneg (h.nonneg i) (rate_nonneg _ _)
  have he : walk ω κ f x = (1 - s) * f x + ∑ i, (κ i * rate ω x (up i x) * f (up i x) +
      κ i * rate ω x (down i x) * f (down i x)) := by
    simp only [walk, LinearMap.coe_mk, AddHom.coe_mk, s, sub_mul, one_mul, Finset.sum_mul]
    rw [sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsB : ∑ i, (κ i * rate ω x (up i x) * B + κ i * rate ω x (down i x) * B) = s * B := by
    simp only [s, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => ?_).trans_eq hsB))).trans_eq
      (show (1 - s) * B + s * B = B by ring))
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs)]
    exact mul_le_mul_of_nonneg_left (hB x) (sub_nonneg.mpr hs)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul, abs_of_nonneg]
    exacts [mul_le_mul_of_nonneg_left (hB _) (hr i), hr i,
      mul_le_mul_of_nonneg_left (hB _) (hd i), hd i]

omit [Fintype G] in
private theorem Small.site (h : Small ω κ ρ) {f : (V → G) → ℝ} (hf : Monotone f)
    {x : V → G} {j : V} (hj : ¬IsMax (x j)) (i : V) :
    -(2 * ρ * (f (up j x) - f x)) ≤
      (rate ω (up j x) (up i (up j x)) * (f (up i (up j x)) - f (up j x)) +
        rate ω (up j x) (down i (up j x)) *
          (f (down i (up j x)) - f (up j x))) -
      (rate ω x (up i x) * (f (up i x) - f x) +
        rate ω x (down i x) * (f (down i x) - f x)) := by
  set y := up j x
  have hxy : x ≤ y := le_up j x
  have hD : 0 ≤ f y - f x := sub_nonneg.mpr (hf hxy)
  have h1 : 0 ≤ f (up i y) - f y := sub_nonneg.mpr (hf (le_up i y))
  have h2 : f (down i x) - f x ≤ 0 := sub_nonpos.mpr (hf (down_le i x))
  have h2' : f (down i y) - f y ≤ 0 := sub_nonpos.mpr (hf (down_le i y))
  by_cases hi : i = j
  · subst hi
    have e : down i y = x := by simp [y, down, up, Order.pred_succ_of_not_isMax hj]
    rw [e]
    have hr := h.lower i y
    rw [e] at hr
    have a1 := mul_nonneg (rate_nonneg (ω := ω) y (up i y)) h1
    have a2 := mul_nonneg (rate_nonneg (ω := ω) x (down i x)) (neg_nonneg.mpr h2)
    have a3 := mul_le_mul_of_nonneg_right hr hD
    have a4 := mul_le_mul_of_nonneg_right (h.upper i x) hD
    linarith
  · have hxi : x i = y i := by simp [y, up, hi]
    have h3 : 0 ≤ f (up i y) - f (up i x) := sub_nonneg.mpr (hf (up_mono i hxy))
    have h4 : 0 ≤ f (down i y) - f (down i x) := sub_nonneg.mpr (hf (down_mono i hxy))
    have a1 := mul_le_mul_of_nonneg_right (h.supermodular.rate_up hxy hxi) h1
    have a2 := mul_le_mul_of_nonneg_right (h.supermodular.rate_down hxy hxi)
      (neg_nonneg.mpr h2')
    have a3 := mul_le_mul_of_nonneg_right (h.upper i x) hD
    have a4 := mul_le_mul_of_nonneg_right (h.lower i x) hD
    have a5 := mul_nonneg (rate_nonneg (ω := ω) x (up i x)) h3
    have a6 := mul_nonneg (rate_nonneg (ω := ω) x (down i x)) h4
    linarith

theorem Small.monotone (h : Small ω κ ρ) {f : (V → G) → ℝ} (hf : Monotone f) :
    Monotone (walk ω κ f) := by
  let _ : LocallyFiniteOrder (V → G) := Fintype.toLocallyFiniteOrder
  rw [monotone_iff_forall_covBy]
  intro x y hxy
  obtain ⟨j, hj, he⟩ := Pi.covBy_iff.mp hxy
  have hy : y = up j x := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp [up, hj.succ_eq]
    · simp [up, hi, he i hi]
  have hm : ¬IsMax (x j) := hj.lt.not_isMax
  have hD : 0 ≤ f (up j x) - f x := sub_nonneg.mpr (hf (le_up j x))
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (h.site hf hm i) (h.nonneg i)
  have h2 : ∑ i, κ i * -(2 * ρ * (f (up j x) - f x)) =
      -((∑ i, κ i) * (2 * ρ) * (f (up j x) - f x)) := by
    rw [← Finset.sum_mul]
    ring
  have h3 := mul_le_mul_of_nonneg_right h.total hD
  simp only [mul_sub, Finset.sum_sub_distrib] at h1 h2
  simp only [hy, walk, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [mul_sub] at h1 h2 h3 ⊢
  linarith

omit [SuccOrder G] [PredOrder G] in
/-- Positive association on the grid. -/
theorem Supermodular.association [OrderBot G] (h : Supermodular ω) {f g : (V → G) → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    pair (fun x => Real.exp (ω x)) f 1 * pair (fun x => Real.exp (ω x)) g 1 ≤
      pair (fun x => Real.exp (ω x)) 1 1 * pair (fun x => Real.exp (ω x)) f g := by
  have H := ConstructiveQFT.Model.Ising3D.ScalingLimit.sum_mul_le_of_logSupermodular
    (W := fun x : V → G => Real.exp (ω x)) (fun x => (Real.exp_pos _).le)
    (fun x y => by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (h x y)) hf hg
  simpa only [pair, Pi.one_apply, mul_one, one_mul, mul_comm (Real.exp _)] using H

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap
end
