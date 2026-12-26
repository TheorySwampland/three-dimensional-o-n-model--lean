module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Projection

/-! An arbitrary collection of eigenvectors is admissible in
the variational test. This turns the posterior estimate into a trace bound
on the positive part and a bound on the trace above twice the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Matrix Finset
open PhaseDiagram.Decay.Deficit.Schatten (eigenvector eigenvector_dot mulVec_eigenvector
  func func_congr func_mul func_mulVec func_transpose func_posSemidef func_add func_id
  func_one dot_func bessel_eigenvector posSemidef_transpose sum_eigenvector)

variable {T : Type} [Fintype T] [DecidableEq T] {K D : Matrix T T ℝ} {L e : ℝ}

theorem func_le (hK : K.PosSemidef) {f : ℝ → ℝ} (hL : 0 ≤ L)
    (hf : ∀ i, f (hK.isHermitian.eigenvalues i) ≤ L) (v : T → ℝ) :
    v ⬝ᵥ func hK.isHermitian f *ᵥ v ≤ L * energy v := by
  rw [dot_func]
  have h := bessel_eigenvector hK.isHermitian v
  rw [← energy_eq] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hL)
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hf i) (sq_nonneg _)

theorem lower_le_op (hK : K.PosSemidef) (hL : 0 ≤ L) (v : T → ℝ) :
    v ⬝ᵥ lower hK L *ᵥ v ≤ L * energy v := by
  apply func_le hK hL
  intro i
  split_ifs with h
  · exact hL
  · exact le_of_not_gt h

theorem kept_op (hK : K.PosSemidef) (L : ℝ) : Op (kept hK L) 1 := by
  intro v
  rw [energy_mulVec, kept_symm, kept_sq]
  apply func_le hK zero_le_one
  intro i
  split_ifs <;> simp

theorem removed_op (hK : K.PosSemidef) (L : ℝ) : Op (removed hK L) 1 := by
  intro v
  rw [energy_mulVec, removed_symm, removed_sq]
  apply func_le hK zero_le_one
  intro i
  split_ifs <;> simp

theorem contract (h : K.IsHermitian) (s : Finset T) :
    Spectral.Contract (fun i : ↥s => eigenvector h i.val) := by
  intro w
  let y (i : ↥s) := w i • eigenvector h i.val
  have he : energy (∑ i, y i) = ∑ i, w i ^ 2 := by
    rw [energy_eq, sum_dotProduct]
    refine sum_congr rfl fun i _ => ?_
    rw [dotProduct_sum, sum_eq_single i]
    · rw [show y i = _ from rfl, smul_dotProduct, dotProduct_smul, eigenvector_dot,
        ite_eq_left rfl, smul_eq_mul, smul_eq_mul, mul_one, sq]
    · intro j _ hj
      have hn : i.val ≠ j.val := fun he => hj (Subtype.ext he.symm)
      simp only [y, smul_dotProduct, dotProduct_smul, eigenvector_dot, ite_eq_right hn, smul_zero]
    · simp
  simpa only [energy, y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he.le

omit [DecidableEq T] in
theorem test_eq {I : Type} [Fintype I] (A : Matrix T T ℝ) (Q : I → T → ℝ) :
    Spectral.test A Q = ∑ i, Q i ⬝ᵥ A *ᵥ Q i := by
  simp only [Spectral.test, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem test_le (h : K.IsHermitian) (s : Finset T) (hb : Spectral.Bound D L e) :
    ∑ i ∈ s, eigenvector h i ⬝ᵥ D *ᵥ eigenvector h i ≤ L * s.card + e := by
  have hp := hb _ (contract h s)
  rw [test_eq, Fintype.card_coe] at hp
  rw [Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  exact hp

theorem positive_part (hK : K.PosSemidef) (hb : Spectral.Bound K L e) :
    ∑ i, max (hK.isHermitian.eigenvalues i - L) 0 ≤ e := by
  have h := test_le hK.isHermitian (indices hK L) hb
  simp only [mulVec_eigenvector, dotProduct_smul, eigenvector_dot, ite_true, smul_eq_mul,
    mul_one] at h
  have he (i : T) : max (hK.isHermitian.eigenvalues i - L) 0 =
      if L < hK.isHermitian.eigenvalues i then hK.isHermitian.eigenvalues i - L else 0 := by
    split_ifs with hi
    · exact max_eq_left (sub_nonneg.mpr hi.le)
    · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))
  simp only [he, ← Finset.sum_filter]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ L]
  unfold indices at h
  linarith only [h]

theorem upper_trace (hK : K.PosSemidef) (hb : Spectral.Bound K L e) :
    (upper hK (2 * L)).trace ≤ 2 * e := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (positive_part hK hb) zero_le_two)
  rw [trace_upper, indices, sum_filter, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with hi
  · linarith only [hi, le_max_left (hK.isHermitian.eigenvalues i - L) 0]
  · exact mul_nonneg zero_le_two (le_max_right _ _)

theorem indices_le (hK : K.PosSemidef) (S : ℝ) :
    S * (indices hK S).card ≤ (upper hK S).trace := by
  rw [trace_upper, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
