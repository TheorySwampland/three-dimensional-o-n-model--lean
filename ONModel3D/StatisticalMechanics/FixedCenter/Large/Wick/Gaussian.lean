module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Trail
import Mathlib.Tactic

/-! Gaussian moments of products of linear forms and trail sums of quadratic
moments, continuity/real-wick.md, lines 64–87. Both follow from the same
integration by parts, solved with the Green function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Function MeasureTheory Finset

variable {V : Type*} [Fintype V] {ι : Type*}

/-- A linear form of the spins. -/
def linear (c ξ : V → ℝ) : ℝ := ∑ y, c y * ξ y

/-- The covariance of two linear forms. -/
def gram (G : V → V → ℝ) (c c' : V → ℝ) : ℝ := ∑ y, ∑ z, c y * G y z * c' z

/-- The product of linear forms times a divided power of the form of `v`. -/
def monomial (c : ι → V → ℝ) (v : V → ℝ) (T : Finset ι) (k : ℕ) (ξ : V → ℝ) : ℝ :=
  (∏ s ∈ T, linear (c s) ξ) * (linear v ξ ^ k / k.factorial)

theorem continuous_linear (c : V → ℝ) : Continuous (linear c) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_apply y)

theorem tame_linear_mul {κ : V → ℝ} (hκ : ∀ y, 0 ≤ κ y) {f : (V → ℝ) → ℝ} (hf : Tame κ f)
    (c : V → ℝ) : Tame κ fun ξ => linear c ξ * f ξ := by
  simp only [linear, sum_mul, mul_assoc]
  exact Tame.sum hκ _ fun y _ => (hf.coord_mul y).const_mul (c y)

theorem tame_prod_mul {κ : V → ℝ} (hκ : ∀ y, 0 ≤ κ y) {f : (V → ℝ) → ℝ} (hf : Tame κ f)
    (c : ι → V → ℝ) (T : Finset ι) : Tame κ fun ξ => (∏ s ∈ T, linear (c s) ξ) * f ξ := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hf
  | insert a s ha ih =>
    simp only [prod_insert ha, mul_assoc]
    exact tame_linear_mul hκ ih _

theorem tame_monomial (c : ι → V → ℝ) (v : V → ℝ) (T : Finset ι) (k : ℕ) :
    Tame (fun _ => 0) (monomial c v T k) := by
  refine tame_prod_mul (fun _ => le_rfl) ?_ c T
  have h : Tame (fun _ => 0) fun ξ => linear v ξ ^ k := by
    induction k with
    | zero => simpa using Tame.const (fun _ => le_rfl) 1
    | succ k ih => simpa only [pow_succ'] using tame_linear_mul (fun _ => le_rfl) ih v
  simpa only [div_eq_inv_mul] using h.const_mul _

variable [DecidableEq V] {J G : V → V → ℝ} {d : V → ℝ}

theorem hasDerivAt_linear (c ξ : V → ℝ) (i : V) (t : ℝ) :
    HasDerivAt (fun t => linear c (update ξ i t)) (c i) t := by
  have h := HasDerivAt.fun_sum (u := univ) fun y _ =>
    (hasDerivAt_update_apply ξ i y t).const_mul (c y)
  refine h.congr_deriv ?_
  simp

variable [DecidableEq ι]

/-- The derivative of a product of linear forms. -/
def slope (c : ι → V → ℝ) (v : V → ℝ) (T : Finset ι) (k : ℕ) (i : V) (ξ : V → ℝ) : ℝ :=
  ∑ t ∈ T, c t i * monomial c v (T.erase t) k ξ +
    v i * if k = 0 then 0 else monomial c v T (k - 1) ξ

theorem hasDerivAt_monomial (c : ι → V → ℝ) (v : V → ℝ) (T : Finset ι) (k : ℕ) (i : V)
    (ξ : V → ℝ) : HasDerivAt (fun t => monomial c v T k (update ξ i t)) (slope c v T k i ξ)
      (ξ i) := by
  have h1 := HasDerivAt.fun_finsetProd (u := T) (f := fun s t => linear (c s) (update ξ i t))
    (f' := fun s => c s i) (x := ξ i) fun s _ => hasDerivAt_linear (c s) ξ i _
  have h2 := ((hasDerivAt_linear v ξ i (ξ i)).fun_pow k).div_const (k.factorial : ℝ)
  have h := h1.fun_mul h2
  simp only [update_eq_self] at h
  refine h.congr_deriv ?_
  rw [slope, sum_mul]
  congr 1
  · refine sum_congr rfl fun s _ => ?_
    rw [monomial, smul_eq_mul]
    ring
  · cases k with
    | zero => simp
    | succ k =>
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Nat.succ_ne_zero, ite_false, monomial, Nat.add_sub_cancel, Nat.factorial_succ,
        Nat.cast_mul]
      field_simp

omit [DecidableEq V] in
theorem tame_slope (c : ι → V → ℝ) (v : V → ℝ) (T : Finset ι) (k : ℕ) (i : V) :
    Tame (fun _ => 0) (slope c v T k i) := by
  refine (Tame.sum (fun _ => le_rfl) _ fun t _ => (tame_monomial c v _ k).const_mul _).add
    (Tame.const_mul ?_ _)
  split_ifs
  · exact Tame.const (fun _ => le_rfl) 0
  · exact tame_monomial c v T (k - 1)

/-- The Gaussian moment of a product of linear forms. -/
def expect (J : V → V → ℝ) (d : V → ℝ) (f : (V → ℝ) → ℝ) : ℝ :=
  moment d (id : V → V) ∅ (average J f)

variable (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (hd : ∀ y, rate J y < d y)
include hJ hJ0 hd

theorem expect_add {f g : (V → ℝ) → ℝ} (hf : Tame (fun _ => 0) f) (hg : Tame (fun _ => 0) g) :
    expect J d (fun ξ => f ξ + g ξ) = expect J d f + expect J d g := by
  rw [expect, expect, expect, ← moment_add (tame_average hJ hJ0 hf) (tame_average hJ hJ0 hg) hd]
  congr 1
  funext r
  exact average_add r

omit hJ hJ0 hd in
theorem expect_const_mul (c : ℝ) (f : (V → ℝ) → ℝ) :
    expect J d (fun ξ => c * f ξ) = c * expect J d f := by
  rw [expect, expect, ← moment_const_mul]
  congr 1
  funext r
  exact average_const_mul c f r

theorem expect_sum {α : Type*} (s : Finset α) {f : α → (V → ℝ) → ℝ}
    (hf : ∀ k ∈ s, Tame (fun _ => 0) (f k)) :
    expect J d (fun ξ => ∑ k ∈ s, f k ξ) = ∑ k ∈ s, expect J d (f k) := by
  simp only [expect]
  rw [← moment_sum (rate_nonneg hJ0) s (fun k hk => tame_average hJ hJ0 (hf k hk)) hd]
  congr 1
  funext r
  exact average_sum s f r

variable (hG : ∀ u w : V → ℝ, (∀ x, d x * u x - ∑ y, J x y * u y = w x) → ∀ x, u x = ∑ y, G x y * w y)
include hG

/-- Integration by parts for one linear factor. -/
theorem expect_linear_mul {f : (V → ℝ) → ℝ} {f' : V → (V → ℝ) → ℝ} (hf : Tame (fun _ => 0) f)
    (hf' : ∀ i, Tame (fun _ => 0) (f' i))
    (h : ∀ i ξ, HasDerivAt (fun t => f (update ξ i t)) (f' i ξ) (ξ i)) (c : V → ℝ) :
    expect J d (fun ξ => linear c ξ * f ξ) = ∑ y, ∑ z, c y * G y z * expect J d (f' z) := by
  have h0 (y : V) : Tame (fun _ => 0) fun ξ : V → ℝ => ξ y * f ξ := hf.coord_mul y
  have key : ∀ i, d i * expect J d (fun ξ => ξ i * f ξ) -
      ∑ y, J i y * expect J d (fun ξ => ξ y * f ξ) = expect J d (f' i) := by
    intro i
    have h1 := average_leg hJ hf.1 (hf' i).1 i (h i)
    have hs : Tame (fun _ => 0) fun ξ : V → ℝ => f ξ * ∑ y, J i y * ξ y := by
      have := tame_linear_mul (fun _ => le_rfl) hf (J i)
      simpa only [linear, mul_comm] using this
    have h2 := moment_sweep (rate_nonneg hJ0) (tame_average hJ hJ0 ((hf' i).add hs)) hd
      (x := (id : V → V)) ∅ i
    rw [← h1, sum_empty, mul_zero, add_zero] at h2
    change d i * expect J d _ = expect J d _ at h2
    rw [h2, expect_add hJ hJ0 hd (hf' i) hs]
    have h3 : (fun ξ : V → ℝ => f ξ * ∑ y, J i y * ξ y) = fun ξ => ∑ y, J i y * (ξ y * f ξ) := by
      funext ξ
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [h3, expect_sum hJ hJ0 hd _ fun y _ => (h0 y).const_mul _]
    simp only [expect_const_mul]
    ring
  have hu := hG (fun i => expect J d fun ξ => ξ i * f ξ) (fun i => expect J d (f' i)) key
  have h4 : (fun ξ => linear c ξ * f ξ) = fun ξ => ∑ y, c y * (ξ y * f ξ) := by
    funext ξ
    rw [linear, sum_mul]
    exact sum_congr rfl fun y _ => by ring
  rw [h4, expect_sum hJ hJ0 hd _ fun y _ => (h0 y).const_mul _]
  refine sum_congr rfl fun y _ => ?_
  rw [expect_const_mul, hu, mul_sum]
  exact sum_congr rfl fun z _ => by ring

/-- The Wick recursion for products of linear forms. -/
theorem expect_insert (c : ι → V → ℝ) (v : V → ℝ) {s : ι} {T : Finset ι} (hs : s ∉ T) (k : ℕ) :
    expect J d (monomial c v (insert s T) k) =
      gram G (c s) v * (if k = 0 then 0 else expect J d (monomial c v T (k - 1))) +
        ∑ t ∈ T, gram G (c s) (c t) * expect J d (monomial c v (T.erase t) k) := by
  have h1 : monomial c v (insert s T) k = fun ξ => linear (c s) ξ * monomial c v T k ξ := by
    funext ξ
    rw [monomial, prod_insert hs, monomial, mul_assoc]
  have h2 := expect_linear_mul hJ hJ0 hd hG (tame_monomial c v T k) (tame_slope c v T k)
    (hasDerivAt_monomial c v T k) (c s)
  have h3 (z : V) : expect J d (slope c v T k z) =
      ∑ t ∈ T, c t z * expect J d (monomial c v (T.erase t) k) +
        v z * if k = 0 then 0 else expect J d (monomial c v T (k - 1)) := by
    have hsl : slope c v T k z = fun ξ => ∑ t ∈ T, c t z * monomial c v (T.erase t) k ξ +
        v z * if k = 0 then 0 else monomial c v T (k - 1) ξ := rfl
    rw [hsl]
    have ht (t : ι) : Tame (fun _ => 0) fun ξ => c t z * monomial c v (T.erase t) k ξ :=
      (tame_monomial c v _ k).const_mul _
    have hl : Tame (fun _ => 0) fun ξ => v z * if k = 0 then 0 else monomial c v T (k - 1) ξ := by
      refine Tame.const_mul ?_ _
      split_ifs
      · exact Tame.const (fun _ => le_rfl) 0
      · exact tame_monomial c v T (k - 1)
    rw [expect_add hJ hJ0 hd (Tame.sum (fun _ => le_rfl) _ fun t _ => ht t) hl,
      expect_sum hJ hJ0 hd _ fun t _ => ht t]
    simp only [expect_const_mul]
    congr 2
    split_ifs
    · have := expect_const_mul (J := J) (d := d) 0 fun _ => 0
      simpa using this
    · rfl
  rw [h1, h2]
  simp only [h3, mul_add, sum_add_distrib, gram, sum_mul, mul_sum]
  rw [add_comm]
  congr 1
  · exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  · have (y : V) : ∑ z, ∑ t ∈ T, c s y * G y z * (c t z * expect J d (monomial c v (T.erase t) k)) =
        ∑ t ∈ T, ∑ z, c s y * G y z * (c t z * expect J d (monomial c v (T.erase t) k)) := sum_comm
    simp only [this]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring

omit hJ hJ0 hd in
/-- Trail sums of quadratic moments are moments of open paths, for sources of any growth
below the Gaussian rate. -/
theorem trail_moment_of_tame {κ : V → ℝ} (hκ : ∀ y, 0 ≤ κ y) (hd : ∀ y, κ y < d y) {c : ι → V → ℝ} {x : ι → V} {a : V → ℝ} {j : ι}
    (hj : c j = a) {h : (V → ℝ) → ℝ} (hh : Tame κ h) {φ : V → (V → ℝ) → ℝ}
    (hφ : ∀ i, Tame κ (φ i))
    (heq : ∀ i, φ i = sweep i fun r => a i * h r + ∑ y, J i y * φ y r) (T : Finset ι)
    (hT : ∀ s ∈ T, c s = Pi.single (x s) 1) (s : ι) :
    trail (fun s t => 2 * gram G (c s) (c t)) j (fun T => moment d x T h) T s =
      2 * ∑ y, c s y * moment d x T (φ y) := by
  induction hn : T.card using Nat.strong_induction_on generalizing T s with
  | _ n ih =>
    subst hn
    have hg (i : V) : Tame κ fun r => a i * h r + ∑ y, J i y * φ y r :=
      (hh.const_mul _).add (Tame.sum hκ _ fun y _ => (hφ y).const_mul _)
    have key : ∀ i, d i * moment d x T (φ i) - ∑ y, J i y * moment d x T (φ y) =
        a i * moment d x T h + 2 * ∑ s ∈ T, if x s = i then moment d x (T.erase s) (φ i) else 0 := by
      intro i
      have h1 := moment_sweep hκ (hg i) hd (x := x) T i
      rw [← heq i, moment_add (hh.const_mul _) (Tame.sum hκ _ fun y _ => (hφ y).const_mul _) hd,
        moment_const_mul, moment_sum hκ _ (fun y _ => (hφ y).const_mul _) hd] at h1
      simp only [moment_const_mul] at h1
      linarith
    have hu := hG (fun i => moment d x T (φ i)) _ key
    rw [trail_eq, hj]
    have h2 : ∀ t ∈ T, (2 * gram G (c s) (c t)) • trail (fun s t => 2 * gram G (c s) (c t)) j
        (fun T => moment d x T h) (T.erase t) t =
          2 * ∑ y, c s y * (G y (x t) * (2 * moment d x (T.erase t) (φ (x t)))) := by
      intro t ht
      rw [ih _ (card_erase_lt_of_mem ht) _ (fun s hs => hT s (mem_of_mem_erase hs)) t rfl, hT t ht]
      have e1 : ∑ y, (Pi.single (x t) 1 : V → ℝ) y * moment d x (T.erase t) (φ y) =
          moment d x (T.erase t) (φ (x t)) := by
        simp [Pi.single_apply]
      have e2 : gram G (c s) (Pi.single (x t) 1) = ∑ y, c s y * G y (x t) := by
        simp [gram, Pi.single_apply]
      rw [e1, e2, smul_eq_mul, mul_assoc, sum_mul]
      congr 1
      exact sum_congr rfl fun y _ => by ring
    rw [sum_congr rfl h2, ← mul_sum, smul_eq_mul, mul_assoc, ← mul_add]
    congr 1
    simp only [hu]
    rw [gram, sum_mul, sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum, sum_mul]
    have e3 : ∑ z, G y z * (a z * moment d x T h + 2 * ∑ s ∈ T,
        if x s = z then moment d x (T.erase s) (φ z) else 0) =
          (∑ z, G y z * a z) * moment d x T h +
            ∑ t ∈ T, G y (x t) * (2 * moment d x (T.erase t) (φ (x t))) := by
      simp only [mul_add, sum_add_distrib, sum_mul]
      congr 1
      · exact sum_congr rfl fun z _ => by ring
      · simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_eq_single (x t) (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
        simp
    rw [e3, mul_add, mul_sum]
    congr 1
    rw [← mul_assoc, mul_sum, sum_mul]
    exact sum_congr rfl fun z _ => by ring

omit hJ in
/-- Trail sums of quadratic moments are moments of open paths. -/
theorem trail_moment {c : ι → V → ℝ} {x : ι → V} {a : V → ℝ} {j : ι}
    (hj : c j = a) {h : (V → ℝ) → ℝ} (hh : Tame (rate J) h) {φ : V → (V → ℝ) → ℝ}
    (hφ : ∀ i, Tame (rate J) (φ i))
    (heq : ∀ i, φ i = sweep i fun r => a i * h r + ∑ y, J i y * φ y r) (T : Finset ι)
    (hT : ∀ s ∈ T, c s = Pi.single (x s) 1) (s : ι) :
    trail (fun s t => 2 * gram G (c s) (c t)) j (fun T => moment d x T h) T s =
      2 * ∑ y, c s y * moment d x T (φ y) :=
  trail_moment_of_tame hG (rate_nonneg hJ0) hd hj hh hφ heq T hT s

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
