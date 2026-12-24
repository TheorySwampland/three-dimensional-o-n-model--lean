module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Growth
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Weight
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Tactic

/-! Moments of the amplitudes against a Gaussian with quadratic factors.
Integration by parts in one amplitude turns the first step of an open path into
one step on the remaining factors, dimer-hit/color-wick.md, lines 163–212. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Function MeasureTheory Set Finset

variable {V : Type*} [Fintype V] {ι : Type*}

/-- The quadratic factors of the vertices in `T`. -/
def square (x : ι → V) (T : Finset ι) (r : V → ℝ) : ℝ := ∏ s ∈ T, r (x s) ^ 2

/-- The integral against a Gaussian with the quadratic factors of `T`. -/
def moment (d : V → ℝ) (x : ι → V) (T : Finset ι) (f : (V → ℝ) → ℝ) : ℝ :=
  ∫ r : V → ℝ, bell (fun y => -d y) r * (square x T r * f r)

variable {κ d : V → ℝ} {x : ι → V} {f g : (V → ℝ) → ℝ}

omit [Fintype V] in
theorem continuous_square (x : ι → V) (T : Finset ι) : Continuous (square x T) :=
  continuous_finsetProd _ fun s _ => (continuous_apply (x s)).pow 2

theorem integrable_moment (hf : Tame κ f) (hd : ∀ y, κ y < d y) (x : ι → V) (T : Finset ι) :
    Integrable fun r : V → ℝ => bell (fun y => -d y) r * (square x T r * f r) :=
  (hf.prod_coord_mul T x 2).integrable hd

theorem moment_add (hf : Tame κ f) (hg : Tame κ g) (hd : ∀ y, κ y < d y) (T : Finset ι) :
    moment d x T (fun r => f r + g r) = moment d x T f + moment d x T g := by
  simp only [moment, mul_add]
  exact integral_add (integrable_moment hf hd x T) (integrable_moment hg hd x T)

theorem moment_const_mul (c : ℝ) (f : (V → ℝ) → ℝ) (T : Finset ι) :
    moment d x T (fun r => c * f r) = c * moment d x T f := by
  simp only [moment]
  rw [← integral_const_mul]
  congr 1
  funext r
  ring

theorem moment_zero (T : Finset ι) : moment d x T (fun _ => 0) = 0 := by
  simp [moment]

theorem moment_sum {α : Type*} (hκ : ∀ y, 0 ≤ κ y) (s : Finset α) {f : α → (V → ℝ) → ℝ}
    (hf : ∀ k ∈ s, Tame κ (f k)) (hd : ∀ y, κ y < d y) (T : Finset ι) :
    moment d x T (fun r => ∑ k ∈ s, f k r) = ∑ k ∈ s, moment d x T (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using moment_zero T
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [moment_add (hf a (mem_insert_self a s))
      (Tame.sum hκ s fun k hk => hf k (mem_insert_of_mem hk)) hd,
      ih fun k hk => hf k (mem_insert_of_mem hk)]

variable [DecidableEq V] [DecidableEq ι]

theorem flux_tame' (hκ : ∀ y, 0 ≤ κ y) (hf : Tame κ f) (i : V) : Tame κ (flux i f) :=
  hf.flux_tame hκ i

theorem sweep_tame (hκ : ∀ y, 0 ≤ κ y) (hf : Tame κ f) (i : V) : Tame κ (sweep i f) :=
  (hf.flux_tame hκ i).coord_mul i

omit [Fintype V] in
private theorem hasDerivAt_square (x : ι → V) (T : Finset ι) (r : V → ℝ) (i : V) (t : ℝ) :
    HasDerivAt (fun t => square x T (update r i t))
      (∑ s ∈ T, if x s = i then 2 * t * square x (T.erase s) (update r i t) else 0) t := by
  have h (s : ι) : HasDerivAt (fun t => update r i t (x s) ^ 2)
      (if x s = i then 2 * t else 0) t := by
    have h1 := (hasDerivAt_update_apply r i (x s) t).fun_pow 2
    refine h1.congr_deriv ?_
    by_cases hs : x s = i
    · simp [hs]
    · simp [hs]
  have h1 := HasDerivAt.fun_finsetProd (u := T) (f := fun s t => update r i t (x s) ^ 2)
    (f' := fun s => if x s = i then 2 * t else 0) (x := t) fun s _ => h s
  refine h1.congr_deriv (sum_congr rfl fun s _ => ?_)
  rw [smul_eq_mul]
  split_ifs
  · rw [square]
    ring
  · rw [mul_zero]

private theorem hasDerivAt_bell (κ : V → ℝ) (r : V → ℝ) (i : V) (t : ℝ) :
    HasDerivAt (fun t => bell κ (update r i t)) (κ i * t * bell κ (update r i t)) t := by
  have h (y : V) : HasDerivAt (fun t => κ y * update r i t y ^ 2 / 2)
      (if y = i then κ i * t else 0) t := by
    have h1 := (((hasDerivAt_update_apply r i y t).fun_pow 2).const_mul (κ y)).div_const 2
    refine h1.congr_deriv ?_
    by_cases hy : y = i
    · subst hy
      simp
      ring
    · simp [hy]
  have h1 := (HasDerivAt.fun_sum (u := univ) fun y _ => h y).exp
  refine h1.congr_deriv ?_
  rw [Finset.sum_ite_eq' univ i, ite_eq_left (Finset.mem_univ i), bell]
  ring

omit [Fintype V] in
private theorem line_eq (r : V → ℝ) (i : V) (t : ℝ) :
    r + t • Pi.single i (1:ℝ) = update r i (r i + t) := by
  funext y
  by_cases h : y = i
  · subst h
    simp
  · simp [h]

omit [Fintype V] in
private theorem hasDerivAt_line {u : (V → ℝ) → ℝ} {u' : ℝ} {r : V → ℝ} {i : V}
    (h : HasDerivAt (fun t => u (update r i t)) u' (r i)) :
    HasDerivAt (fun t : ℝ => u (r + t • Pi.single i (1:ℝ))) u' 0 := by
  simp only [line_eq]
  have h1 : HasDerivAt (fun t => u (update r i t)) u' (r i + 0) := by simpa using h
  exact h1.comp_const_add (r i) 0

/-- One step of an open path under the integral. -/
theorem moment_sweep (hκ : ∀ y, 0 ≤ κ y) (hg : Tame κ g) (hd : ∀ y, κ y < d y) (T : Finset ι)
    (i : V) : d i * moment d x T (sweep i g) = moment d x T g +
      2 * ∑ s ∈ T, if x s = i then moment d x (T.erase s) (sweep i g) else 0 := by
  let B := bell fun y => -d y
  let F := flux i g
  have hF : Tame κ F := flux_tame' hκ hg i
  have hS : Tame κ (sweep i g) := sweep_tame hκ hg i
  let u (r : V → ℝ) : ℝ := B r * square x T r
  let u' (r : V → ℝ) : ℝ := -d i * r i * B r * square x T r +
    B r * ∑ s ∈ T, if x s = i then 2 * r i * square x (T.erase s) r else 0
  have hu (r : V → ℝ) : HasDerivAt (fun t => u (update r i t)) (u' r) (r i) := by
    have h := (hasDerivAt_bell (fun y => -d y) r i (r i)).fun_mul (hasDerivAt_square x T r i (r i))
    simp only [update_eq_self] at h
    exact h
  have hv (r : V → ℝ) : HasDerivAt (fun t => F (update r i t)) (g r) (r i) := by
    have h := hasDerivAt_flux i hg.1 r (r i)
    rwa [update_eq_self] at h
  have e1 (r : V → ℝ) : u' r * F r = -(d i * (B r * (square x T r * sweep i g r))) +
      2 * ∑ s ∈ T, if x s = i then B r * (square x (T.erase s) r * sweep i g r) else 0 := by
    simp only [u', sweep_eq_flux]
    rw [add_mul, mul_sum, mul_sum, sum_mul]
    congr 1
    · simp only [F]
      ring
    · refine sum_congr rfl fun s _ => ?_
      split_ifs
      · simp only [F]
        ring
      · ring
  have hi1 : Integrable fun r => B r * (square x T r * sweep i g r) := integrable_moment hS hd x T
  have hi2 (s : ι) : Integrable fun r : V → ℝ =>
      if x s = i then B r * (square x (T.erase s) r * sweep i g r) else 0 := by
    split_ifs
    · exact integrable_moment hS hd x _
    · exact integrable_zero _ _ _
  have hi3 : Integrable fun r => 2 * ∑ s ∈ T,
      if x s = i then B r * (square x (T.erase s) r * sweep i g r) else 0 :=
    (integrable_finsetSum _ fun s _ => hi2 s).const_mul 2
  have hi4 : Integrable fun r => -(d i * (B r * (square x T r * sweep i g r))) :=
    (hi1.const_mul _).neg
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (V → ℝ))) (f := u) (f' := u') (g := F) (g' := g)
    (v := Pi.single i (1:ℝ)) (B := ContinuousLinearMap.mul ℝ ℝ)
    (by
      simp only [ContinuousLinearMap.mul_apply', e1]
      exact hi4.add hi3)
    (by
      simp only [ContinuousLinearMap.mul_apply', u, mul_assoc]
      exact integrable_moment hg hd x T)
    (by
      simp only [ContinuousLinearMap.mul_apply', u, mul_assoc]
      exact integrable_moment hF hd x T)
    (fun r _ => hasDerivAt_line (hu r)) (fun r _ => hasDerivAt_line (hv r))
  simp only [ContinuousLinearMap.mul_apply', e1] at key
  rw [integral_add hi4 hi3, integral_neg, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun s _ => hi2 s] at key
  have e2 : ∫ r, u r * g r = moment d x T g := by
    simp only [u, mul_assoc]
    rfl
  have e3 (s : ι) : (∫ r : V → ℝ, if x s = i then B r * (square x (T.erase s) r * sweep i g r) else 0) =
      if x s = i then moment d x (T.erase s) (sweep i g) else 0 := by
    split_ifs
    · rfl
    · simp
  simp only [e2, e3] at key
  change moment d x T g = -(-(d i * moment d x T (sweep i g)) + _) at key
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
