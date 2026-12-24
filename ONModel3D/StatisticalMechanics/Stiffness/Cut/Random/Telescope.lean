module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Laplace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The increments of a monotone function of independent parameters under a
shift of one parameter, summed over all parameters of one width, are bounded by
the increment under a common shift. A long shift is split into equal steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℝ} {σ B t : ℝ} {A : Finset ι}
  {Φ : (ι → ℝ) → ℝ}

/-- Raise the parameters in `A`. -/
def raise (A : Finset ι) (t : ℝ) : ι → ℝ := ∑ a ∈ A, Pi.single a t

omit [Fintype ι] in
theorem raise_apply (A : Finset ι) (t : ℝ) (a : ι) : raise A t a = if a ∈ A then t else 0 := by
  simp only [raise, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]

omit [Fintype ι] in
theorem raise_nonneg (A : Finset ι) (ht : 0 ≤ t) : 0 ≤ raise A t := fun a => by
  rw [raise_apply]
  split_ifs
  exacts [ht, le_rfl]

theorem cost_raise (hA : ∀ a ∈ A, s a = σ) (t : ℝ) :
    ∑ a, |raise A t a| / s a = A.card * (|t| / σ) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_subset (Finset.subset_univ A)]
  · exact Finset.sum_congr rfl fun a ha => by rw [raise_apply, ite_eq_left ha, hA a ha]
  · intro a _ ha
    rw [raise_apply, ite_eq_right ha, abs_zero, zero_div]

theorem cost_single (a : ι) (t : ℝ) : ∑ b, |(Pi.single a t : ι → ℝ) b| / s b = |t| / s a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, abs_zero, zero_div])
    fun h => (h (Finset.mem_univ a)).elim, Pi.single_eq_same]

omit [Fintype ι] in
theorem single_nonneg (a : ι) (ht : 0 ≤ t) : (0 : ι → ℝ) ≤ Pi.single a t :=
  Pi.single_nonneg.mpr ht

section Shift

variable (hs : ∀ a, 0 < s a) (hm : Measurable Φ) (hmono : Monotone Φ) (hB : ∀ ξ, |Φ ξ| ≤ B)
include hs hm hB

omit [Fintype ι] [DecidableEq ι] hs hB in
theorem measurable_shift (v : ι → ℝ) : Measurable fun ξ => Φ (ξ + v) :=
  hm.comp (measurable_id.add_const v)

omit [DecidableEq ι] in
theorem integrable_shift (v : ι → ℝ) : Integrable (fun ξ => Φ (ξ + v)) (noise s) :=
  have := isProbabilityMeasure_noise hs
  integrable_of_bounded (measurable_shift hm v) fun _ => hB _

omit [DecidableEq ι] in
theorem increment_add (u v : ι → ℝ) : ∫ ξ, (Φ (ξ + (u + v)) - Φ ξ) ∂noise s =
    ∫ ξ, (Φ (ξ + u + v) - Φ (ξ + u)) ∂noise s + ∫ ξ, (Φ (ξ + u) - Φ ξ) ∂noise s := by
  have i1 := integrable_shift hs hm hB (u + v)
  have i2 := integrable_shift hs hm hB u
  have i3 := integrable_shift hs hm hB 0
  simp only [add_zero, ← add_assoc] at i1 i3
  refine Eq.trans ?_ (integral_add (f := fun ξ => Φ (ξ + u + v) - Φ (ξ + u))
    (g := fun ξ => Φ (ξ + u) - Φ ξ) (i1.sub i2) (i2.sub i3))
  exact integral_congr_ae (ae_of_all _ fun ξ => by simp only [← add_assoc]; ring)

include hmono

omit [DecidableEq ι] in
/-- The increment of a monotone function at shifted parameters. -/
theorem increment_shift_le {v : ι → ℝ} (hv : 0 ≤ v) (u : ι → ℝ) :
    ∫ ξ, (Φ (ξ + u + v) - Φ (ξ + u)) ∂noise s ≤
      Real.exp (∑ a, |u a| / s a) * ∫ ξ, (Φ (ξ + v) - Φ ξ) ∂noise s := by
  refine integral_shift_le hs (g := fun ξ => Φ (ξ + v) - Φ ξ) ((measurable_shift hm v).sub hm)
    (fun ξ => sub_nonneg.mpr (hmono (le_add_of_nonneg_right hv))) (B := B + B) (fun ξ => ?_) u
  exact (abs_sub _ _).trans (add_le_add (hB _) (hB _))

theorem sum_single_le (hA : ∀ a ∈ A, s a = σ) (ht : 0 ≤ t) :
    ∑ a ∈ A, ∫ ξ, (Φ (ξ + Pi.single a t) - Φ ξ) ∂noise s ≤
      Real.exp (A.card * (t / σ)) * ∫ ξ, (Φ (ξ + raise A t) - Φ ξ) ∂noise s := by
  induction A using Finset.induction_on with
  | empty => simp [raise]
  | insert b A hb ih =>
    have hσ : 0 < σ := hA b (Finset.mem_insert_self b A) ▸ hs b
    have hA' : ∀ a ∈ A, s a = σ := fun a ha => hA a (Finset.mem_insert_of_mem ha)
    have h1 := ih hA'
    have h0 (v : ι → ℝ) (hv : 0 ≤ v) : 0 ≤ ∫ ξ, (Φ (ξ + v) - Φ ξ) ∂noise s :=
      integral_nonneg fun ξ => sub_nonneg.mpr (hmono (le_add_of_nonneg_right hv))
    let r := raise A t
    let v : ι → ℝ := Pi.single b t
    have e1 : ∫ ξ, (Φ (ξ + v) - Φ ξ) ∂noise s ≤
        Real.exp (A.card * (t / σ)) * ∫ ξ, (Φ (ξ + r + v) - Φ (ξ + r)) ∂noise s := by
      have h2 := integral_shift_le hs (g := fun ξ => Φ (ξ + r + v) - Φ (ξ + r))
        ((hm.comp ((measurable_id.add_const r).add_const v)).sub (measurable_shift hm r))
        (fun ξ => sub_nonneg.mpr (hmono (le_add_of_nonneg_right (single_nonneg b ht))))
        (B := B + B) (fun ξ => (abs_sub _ _).trans (add_le_add (hB _) (hB _))) (-r)
      simp only [neg_add_cancel_right, Pi.neg_apply, abs_neg] at h2
      rwa [cost_raise hA', abs_of_nonneg ht] at h2
    have e2 : raise (insert b A) t = r + v := by
      rw [raise, Finset.sum_insert hb, add_comm]
      rfl
    have e3 : ∫ ξ, (Φ (ξ + raise (insert b A) t) - Φ ξ) ∂noise s =
        ∫ ξ, (Φ (ξ + r + v) - Φ (ξ + r)) ∂noise s + ∫ ξ, (Φ (ξ + r) - Φ ξ) ∂noise s := by
      rw [e2]
      exact increment_add hs hm hB r v
    rw [Finset.sum_insert hb, e3, Finset.card_insert_of_notMem hb]
    have h4 : Real.exp (A.card * (t / σ)) ≤ Real.exp (((A.card + 1 : ℕ) : ℝ) * (t / σ)) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (div_nonneg ht hσ.le))
      push_cast
      linarith only
    have h5 : 0 ≤ ∫ ξ, (Φ (ξ + r + v) - Φ (ξ + r)) ∂noise s + ∫ ξ, (Φ (ξ + r) - Φ ξ) ∂noise s :=
      add_nonneg (integral_nonneg fun ξ => sub_nonneg.mpr
        (hmono (le_add_of_nonneg_right (single_nonneg b ht)))) (h0 r (raise_nonneg A ht))
    refine (add_le_add e1 h1).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right h4 h5

/-- A shift split into equal steps. -/
theorem single_steps_le (a : ι) (ht : 0 ≤ t) (k : ℕ) :
    ∫ ξ, (Φ (ξ + Pi.single a (k * t)) - Φ ξ) ∂noise s ≤
      k * Real.exp (k * t / s a) * ∫ ξ, (Φ (ξ + Pi.single a t) - Φ ξ) ∂noise s := by
  have h0 : 0 ≤ ∫ ξ, (Φ (ξ + Pi.single a t) - Φ ξ) ∂noise s :=
    integral_nonneg fun ξ => sub_nonneg.mpr (hmono (le_add_of_nonneg_right (single_nonneg a ht)))
  induction k with
  | zero => simp
  | succ k ih =>
    let u : ι → ℝ := Pi.single a (k * t)
    let v : ι → ℝ := Pi.single a t
    have e2 : (Pi.single a (((k + 1 : ℕ) : ℝ) * t) : ι → ℝ) = u + v := by
      rw [← Pi.single_add]
      push_cast
      rw [add_mul, one_mul]
    have e3 : ∫ ξ, (Φ (ξ + Pi.single a (((k + 1 : ℕ) : ℝ) * t)) - Φ ξ) ∂noise s =
        ∫ ξ, (Φ (ξ + u + v) - Φ (ξ + u)) ∂noise s + ∫ ξ, (Φ (ξ + u) - Φ ξ) ∂noise s := by
      rw [e2]
      exact increment_add hs hm hB u v
    have h1 := increment_shift_le hs hm hmono hB (single_nonneg a ht) u
    rw [cost_single, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) ht)] at h1
    have h2 : Real.exp (k * t / s a) ≤ Real.exp (((k + 1 : ℕ) : ℝ) * t / s a) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ht)
        (hs a).le)
      push_cast
      linarith only
    rw [e3]
    refine (add_le_add h1 ih).trans ?_
    calc
      _ = ((k + 1 : ℕ) : ℝ) * (Real.exp (k * t / s a) *
          ∫ ξ, (Φ (ξ + Pi.single a t) - Φ ξ) ∂noise s) := by push_cast; ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h0) (Nat.cast_nonneg _)

end Shift

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end
