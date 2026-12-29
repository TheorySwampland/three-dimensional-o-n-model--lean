module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Comparison with two lines on the positive time axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open Filter Set
open scoped Topology

variable {f g : ℝ → ℝ} {a b R K P Q : ℝ}

/-- A straight lower comparison on a half-line. -/
theorem line (hf : ∀ t ≥ a, HasDerivAt f (g t) t)
    (hd : ∀ t ≥ a, f t = b+R*(t-a) → R < g t)
    (hb : b ≤ f a) {t : ℝ} (ht : a ≤ t) : b+R*(t-a) ≤ f t := by
  let B (u : ℝ) := -(b+R*(u-a))
  have h (u : ℝ) : HasDerivAt B (-R) u := by
    have hv := ((((hasDerivAt_id' u).sub_const a).const_mul R).const_add b).neg
    rw [mul_one] at hv
    exact hv
  have hc : ContinuousOn (fun x => -f x) (Icc a t) :=
    fun x hx => (hf x hx.1).neg.continuousAt.continuousWithinAt
  have he : -f a ≤ B a := by simpa [B] using hb
  have hr : ∀ x ∈ Ico a t, HasDerivWithinAt (fun y => -f y) (-g x) (Ici x) x :=
    fun x hx => (hf x hx.1).neg.hasDerivWithinAt
  have hw := image_le_of_deriv_right_lt_deriv_boundary hc hr he h
    (fun x hx hz => neg_lt_neg (hd x hx.1 (neg_injective hz))) (right_mem_Icc.mpr ht)
  exact neg_le_neg_iff.mp hw

/-- The envelope need not be uniform on the negative time axis. A linear
upper bound and a derivative estimate whenever the absolute value is
large already suffice on the positive half-line. -/
theorem bounded (hK : 0 ≤ K) (hf : ∀ᶠ t in atTop, HasDerivAt f (g t) t)
    (hl : ∀ᶠ t in atTop, f t ≤ K*(1+t))
    (hP : 0 ≤ P) (hQ : 0 < Q)
    (hd : ∀ᶠ t in atTop, |f t| ≤ P + Q*g t) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop, |f t| ≤ A := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (hf.and (hl.and hd))
  let A := P + Q*(K+1) + |f b|
  have ha : P + Q*(K+1) ≤ A := le_add_of_nonneg_right (abs_nonneg _)
  have hb' : -A ≤ f b := (neg_le_neg (show |f b| ≤ A from
    le_add_of_nonneg_left (by positivity))).trans (neg_abs_le _)
  refine ⟨A,by unfold A; positivity,?_⟩
  filter_upwards [eventually_ge_atTop b] with x hx
  refine abs_le.mpr ⟨?_,?_⟩
  · have h := line (R := 0) (b := -A) (fun t ht => (hb t ht).1) ?_ hb' hx
    · simpa only [zero_mul,add_zero] using h
    intro t ht hEq
    have hu := (hb t ht).2.2
    rw [hEq,zero_mul,add_zero,abs_neg] at hu
    apply pos_of_mul_pos_right _ hQ.le
    linarith only [hu,le_abs_self A,ha,hQ,mul_nonneg hQ.le hK]
  by_contra! hg
  let y := x+(K*(1+x)-f x)+1
  have hy : x ≤ y := by unfold y; linarith only [(hb x hx).2.1]
  have h : f x + (K+1)*(y-x) ≤ f y := by
    refine line (fun t ht => (hb t (hx.trans ht)).1) ?_ le_rfl hy
    intro t ht hEq
    have hu := (le_abs_self (f t)).trans (hb t (hx.trans ht)).2.2
    apply lt_of_mul_lt_mul_left _ hQ.le
    linarith only [hu,hEq,ha,hg,mul_nonneg (by positivity : 0 ≤ K+1) (sub_nonneg.mpr ht)]
  have hu := (hb y (hx.trans hy)).2.1
  unfold y at h hu
  linarith only [h,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
