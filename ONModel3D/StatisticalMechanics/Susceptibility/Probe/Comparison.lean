module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Semicircle

/-! The two-background inequality before optimization and its scalar
minimization over positive test profiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

open Filter Plane
open scoped Topology

variable {N : ℕ+} {V : Type} [Fintype V]

theorem comparison {E : Type} [Fintype E] [DecidableEq V] {D : ℝ} (A : Frame N V E D)
    (f : V → ℝ) {w : V → ℝ} (hw : ∀ y, 0 < w y) (x : V) :
    A.m f x ^ 2 ≤
      (∑ y, w y * A.T f x y) * (∑ y, f y ^ 2 / w y * A.K x y) := by
  have hf (t : ℝ) (y : V) : HasDerivAt (fun _ : ℝ => f y) (0 : ℝ) t := hasDerivAt_const _ _
  have hg (t : ℝ) (y : V) : HasDerivAt (fun s : ℝ => (s • w) y) (w y) t :=
    by simpa only [one_mul, Pi.smul_apply, smul_eq_mul] using (hasDerivAt_id' t).mul_const (w y)
  have hm : Continuous (fun t : ℝ => read A f (t • w) x A.i ^ 2) :=
    Continuous.pow (continuous_iff_continuousAt.mpr fun t =>
      (deriv_read A (f := fun _ => f) (f' := fun _ _ => 0) (g := fun s => s • w)
        (g' := fun _ => w) hf hg (fun _ => continuous_const) (fun _ => continuous_const)
        x A.i t).continuousAt) 2
  have hk (y : V) : Continuous (fun t : ℝ => kernel A f (t • w) x y) :=
    continuous_kernel A (f := fun _ => f) (f' := fun _ _ => 0) (g := fun s => s • w)
      (g' := fun _ => w) hf hg (fun _ => continuous_const) (fun _ => continuous_const) x y
  have hc : Continuous (fun t : ℝ => (∑ y, w y * kernel A f (t • w) x y) *
      ∑ y, (t^2 * w y + f y ^ 2 / w y) * A.K x y) :=
    (continuous_finsetSum _ fun y _ => (hk y).const_mul _).mul
      (continuous_finsetSum _ fun _ _ => by fun_prop)
  have h := le_of_tendsto_of_tendsto
    ((hm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact semicircle_field A f hw ht x)
  simpa only [zero_smul, read_zero, kernel_zero, zero_pow two_ne_zero, zero_mul, zero_add] using h

theorem optimize_pos {p q : V → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) {M : ℝ}
    (h : ∀ w : V → ℝ, (∀ y, 0 < w y) → M^2 ≤ (∑ y, w y * p y) * (∑ y, q y / w y))
    {r : ℝ} (hr : 0 < r) :
    M ≤ ∑ y, Real.sqrt (p y + r) * Real.sqrt (q y + r) := by
  let w (y : V) := Real.sqrt (q y + r) / Real.sqrt (p y + r)
  have hpr (y : V) := add_pos_of_nonneg_of_pos (hp y) hr
  have hqr (y : V) := add_pos_of_nonneg_of_pos (hq y) hr
  have hw (y : V) : 0 < w y :=
    div_pos (Real.sqrt_pos.2 (hqr _)) (Real.sqrt_pos.2 (hpr _))
  let s (y : V) := Real.sqrt (p y + r) * Real.sqrt (q y + r)
  have hp' (y : V) : w y * p y ≤ s y := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr.le) (hw y).le).trans_eq ?_
    unfold w
    rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.2 (hpr y)).ne']
    unfold s
    rw [mul_right_comm, ← sq, Real.sq_sqrt (hpr y).le, mul_comm]
  have hq' (y : V) : q y / w y ≤ s y := by
    refine (div_le_div_of_nonneg_right (le_add_of_nonneg_right hr.le) (hw y).le).trans_eq ?_
    rw [div_eq_iff (hw y).ne']
    unfold s w
    rw [← mul_div_assoc, eq_div_iff (Real.sqrt_pos.2 (hpr y)).ne', mul_assoc, ← sq,
      Real.sq_sqrt (hqr y).le, mul_comm]
  have hn : 0 ≤ ∑ y, s y := Finset.sum_nonneg fun y _ => by unfold s; positivity
  have he := (h w hw).trans (mul_le_mul (Finset.sum_le_sum fun y _ => hp' y)
    (Finset.sum_le_sum fun y _ => hq' y) (Finset.sum_nonneg fun y _ =>
      div_nonneg (hq y) (hw y).le) hn)
  exact (le_abs_self M).trans (abs_le_of_sq_le_sq (by rw [sq (∑ y, s y)]; exact he) hn)

theorem optimize {p q : V → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) {M : ℝ}
    (h : ∀ w : V → ℝ, (∀ y, 0 < w y) → M^2 ≤ (∑ y, w y * p y) * (∑ y, q y / w y)) :
    M ≤ ∑ y, Real.sqrt (p y) * Real.sqrt (q y) := by
  have hc : Continuous (fun r : ℝ => ∑ y, Real.sqrt (p y + r) * Real.sqrt (q y + r)) :=
    continuous_finsetSum _ fun _ _ => by fun_prop
  have he := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := M)) ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact optimize_pos hp hq h hr)
  simpa only [add_zero] using he

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
