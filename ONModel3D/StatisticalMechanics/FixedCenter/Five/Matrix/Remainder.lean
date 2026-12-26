module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Dissipation
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Jacobi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! A dimension-free quadratic error bound for the logarithmic Jacobian of
the replica perturbation, including the oppositely directed short step. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix Real Set

private theorem abs_sub_deriv_le {f g h : ℝ → ℝ} {K : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (h s) s)
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, |h s| ≤ K) :
    |f 1 - f 0 - g 0| ≤ K := by
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun _ hs => (hf _ hs).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hc
    (fun _ hs => hf _ (Ioo_subset_Icc_self hs))
  rw [sub_zero, div_one] at he
  rw [← he]
  have hs : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2.le
  have hc' : ContinuousOn g (Icc 0 t) :=
    fun _ hx => (hg _ (hs hx)).continuousAt.continuousWithinAt
  obtain ⟨r, hr, he'⟩ := exists_hasDerivAt_eq_slope g h ht.1 hc'
    (fun _ hx => hg _ (hs (Ioo_subset_Icc_self hx)))
  rw [sub_zero, eq_div_iff ht.1.ne'] at he'
  rw [← he', abs_mul, abs_of_pos ht.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) ht.2.le).trans (hh r (hs (Ioo_subset_Icc_self hr)))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M L J : Matrix ι ι ℝ} {q C : ℝ}

/-- The second derivative of log det is minus the trace of the squared resolvent. -/
theorem abs_log_det_sub_trace_le {K : ℝ}
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 + s • M).det)
    (hk : ∀ s ∈ Icc (0 : ℝ) 1, hsSq ((1 + s • M)⁻¹ * M) ≤ K) :
    |log (1 + M).det - trace M| ≤ K := by
  have h := abs_sub_deriv_le (fun s hs => hasDerivAt_log_det_one_add_smul (hu s hs))
    (fun s hs => hasDerivAt_trace_inv_mul (hu s hs)) (K := K) (fun s hs => by
      rw [abs_neg]
      exact (abs_trace_sq_le_hsSq _).trans (hk s hs))
  simpa using h

/-- The same bound applies with no lower spectral bound on the Jacobian `J`. -/
theorem Dissipative.abs_log_det_sub_trace_le (hL : Dissipative L q) (hJ : Upper J C)
    (hC0 : 0 ≤ C) (hC : C + 1 ≤ q) :
    |log (1 + L * J).det - trace (L * J)| ≤ hsSq J := by
  have hU (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : Upper (s • J) C :=
    (hJ.smul hs.1).mono (mul_le_of_le_one_left hC0 hs.2)
  apply Linear.abs_log_det_sub_trace_le
  · intro s hs
    rw [← Matrix.mul_smul]
    exact hL.isUnit_det (hU s hs) (by linarith)
  intro s hs
  rw [← Matrix.mul_smul, ← Matrix.mul_assoc]
  exact hL.hsSq_inverse_mul_le (hU s hs) hC J

/-- Scaled form. For the reverse perturbation take `r = -ℓ` and use the lower bound on `J`. -/
theorem Dissipative.log_det_smul (hL : Dissipative L q) {r : ℝ} (hJ : Upper (r • J) C)
    (hC0 : 0 ≤ C) (hC : C + 1 ≤ q) :
    0 < (1 + r • (L * J)).det ∧
      |log (1 + r • (L * J)).det - r * trace (L * J)| ≤ r ^ 2 * hsSq J := by
  have hp := hL.det_pos hJ hC0 (by linarith)
  have h := hL.abs_log_det_sub_trace_le hJ hC0 hC
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, hsSq_smul] at h
  exact ⟨by rwa [Matrix.mul_smul] at hp, h⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
