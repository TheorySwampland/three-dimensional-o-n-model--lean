module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Comparison
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Derivative

/-! The finite-volume overlap of two transverse kernels, as used in overlap.md
and gap.md. It gives a row-wise square-root error bounded by the deficit in
the weighted susceptibility. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

theorem overlap (hf : ∀ x, 0 ≤ f x) (x : V) :
    A.m f x ≤ ∑ y, f y * Real.sqrt (A.K x y * A.T f x y) := by
  have h := optimize (T_nonneg A f x)
    (q := fun y => f y ^ 2 * A.K x y) (fun y => mul_nonneg (sq_nonneg _) (K_nonneg A x y))
    (M := A.m f x) (fun w hw => by
      simpa only [div_mul_eq_mul_div] using comparison A f hw x)
  refine h.trans_eq (Finset.sum_congr rfl fun y _ => ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hf y), Real.sqrt_mul (K_nonneg A x y)]
  ring

theorem overlap_row {t : ℝ} (ht : 0 < t) {b : V → ℝ} (hb : ∀ x, 0 ≤ b x) (x : V) :
    (∑ y, b y * A.T (t • b) x y) ≤ ∑ y, b y * Real.sqrt (A.K x y * A.T (t • b) x y) := by
  have h := overlap A (f := t • b) (fun y => mul_nonneg ht.le (hb y)) x
  rw [ward] at h
  refine le_of_mul_le_mul_left ?_ ht
  simpa only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc] using h

theorem root_error {t : ℝ} (ht : 0 < t) {b : V → ℝ} (hb : ∀ x, 0 ≤ b x) (x : V) :
    (∑ y, b y * (Real.sqrt (A.T (t • b) x y) - Real.sqrt (A.K x y))^2) ≤
      A.source b x - row A b x t := by
  have h (y : V) : b y * (Real.sqrt (A.T (t • b) x y) - Real.sqrt (A.K x y)) ^ 2 =
      b y * A.K x y + b y * A.T (t • b) x y -
      2 * (b y * Real.sqrt (A.K x y * A.T (t • b) x y)) := by
    rw [sub_sq, Real.sq_sqrt (K_nonneg A x y), Real.sq_sqrt (T_nonneg A _ _ _),
      Real.sqrt_mul (K_nonneg A x y)]
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Frame.source, row]
  linarith only [overlap_row A ht hb x]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
