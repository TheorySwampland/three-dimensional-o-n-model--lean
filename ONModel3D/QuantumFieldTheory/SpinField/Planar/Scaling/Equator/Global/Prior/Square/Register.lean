module

public import UniqueCFT.Entropy.Pinned.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two separate records of a pure state

Keep the outcome of the second record in a classical register next to
the system. Tracing out the register can only lower the entropy gain of
the first record. The difference of the two gains is therefore at most
the classical information shared by the two outcomes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square

open Matrix MeasureTheory UniqueCFT.Entropy UniqueCFT.Entropy.Pinned

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
  {s t u U Z E D A : Finset ι}

/-- Shannon entropy of the outcomes on a finite set of bits. -/
def shannon (s : Finset ι) : ℝ := -∑ p : Pattern s, weight ν p * Real.log (weight ν p)

private theorem mul_log_mul (a b : ℝ) :
    a * b * Real.log (a * b) = a * (b * Real.log b) + a * Real.log a * b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [Real.log_mul ha hb]
  ring

theorem shannon_split (hd : Disjoint s t) (hu : s ∪ t = u) :
    shannon ν u = shannon ν s + ∑ p : Pattern s, weight ν p * shannon (PinnedLaw ν p) t := by
  unfold shannon
  rw [← (split hd hu).symm.sum_comp, Fintype.sum_prod_type]
  simp only [weight_split, mul_log_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_weight,
    mul_one, mul_neg, Finset.sum_neg_distrib]
  ring

theorem weight_swap (hd : Disjoint s t) (p : Pattern s) (q : Pattern t) :
    weight ν p * weight (PinnedLaw ν p) q = weight ν q * weight (PinnedLaw ν q) p := by
  rw [← weight_split ν hd rfl, ← weight_split ν hd.symm (Finset.union_comm t s),
    split_symm_swap hd rfl]

theorem pinned_swap (hd : Disjoint s t) (p : Pattern s) (q : Pattern t) :
    PinnedLaw (PinnedLaw ν p) q = PinnedLaw (PinnedLaw ν q) p := by
  rw [pinned_pinned ν hd rfl, pinned_pinned ν hd.symm (Finset.union_comm t s),
    split_symm_swap hd rfl]

private def joint (U E D A : Finset ι) (e : Pattern E) :
    Matrix (Pattern D × Pattern A) (Pattern D × Pattern A) ℝ :=
  Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)
    (blockDiagonal fun d : Pattern D => weight (PinnedLaw ν e) d • branch (PinnedLaw ν e) (U \ E) A d)

private theorem joint_apply (e : Pattern E) (d d' : Pattern D) (a a' : Pattern A) :
    joint ν U E D A e (d, a) (d', a') =
      if d = d' then weight (PinnedLaw ν e) d * branch (PinnedLaw ν e) (U \ E) A d a a' else 0 := by
  simp [joint, reindex_apply, blockDiagonal_apply']

private theorem joint_posSemidef (e : Pattern E) : (joint ν U E D A e).PosSemidef :=
  (blocks_posSemidef fun d => (reduction_posSemidef _ _ _).smul (weight_nonneg _ d)).submatrix _

private theorem joint_trace (e : Pattern E) : (joint ν U E D A e).trace = 1 := by
  rw [joint, trace_reindex, trace_blockDiagonal]
  simp only [trace_smul, branch, reduction_trace, smul_eq_mul, mul_one, sum_weight]

private theorem traceLeft_register {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq τ]
    (M : τ → Matrix κ κ ℝ) :
    traceLeft (Matrix.reindex (Equiv.prodComm κ τ) (Equiv.prodComm κ τ) (blockDiagonal M)) =
      ∑ d, M d := by
  ext a b
  simp [traceLeft_apply, reindex_apply, Matrix.sum_apply]

private theorem joint_average (he : E ⊆ U) (hd : D ⊆ U \ E) (ha : A ⊆ U \ (E ∪ D)) :
    ∑ e : Pattern E, weight ν e • joint ν U E D A e =
      Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)
        (blockDiagonal fun d : Pattern D => weight ν d • branch ν U A d) := by
  obtain ⟨hd', hed⟩ := Finset.subset_sdiff.mp hd
  have hE : E ⊆ U \ D := Finset.subset_sdiff.mpr ⟨he, hed.symm⟩
  have hA : A ⊆ (U \ D) \ E := by rwa [Finset.sdiff_sdiff_left', ← Finset.sdiff_union_distrib,
    Finset.union_comm D E]
  ext ⟨d, a⟩ ⟨d', a'⟩
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, joint_apply, smul_eq_mul]
  by_cases h : d = d'
  · subst h
    have hb := congrFun (congrFun (average_branch (PinnedLaw ν d) hE hA) a) a'
    rw [Matrix.sum_apply] at hb
    simp only [Matrix.smul_apply, smul_eq_mul] at hb
    simp only [ite_true, reindex_apply, submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.swap_prod_mk, blockDiagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    change _ = weight ν d * reduction (PinnedLaw ν d) A ((U \ D) \ A) a a'
    rw [← hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← mul_assoc, ← mul_assoc, weight_swap ν hed.symm e d]
    congr 1
    unfold branch
    rw [pinned_swap ν hed.symm e d, show (U \ E) \ D = (U \ D) \ E by
      ext; simp only [Finset.mem_sdiff]; tauto]
  · simp [h, reindex_apply, blockDiagonal_apply']

private theorem entropy_branches (V D A : Finset ι) :
    entropy (blockDiagonal fun d : Pattern D => weight ν d • branch ν V A d) = shannon ν D +
      ∑ d : Pattern D, weight ν d * finiteEntropy (PinnedLaw ν d) (V \ D) A := by
  rw [entropy_register (M := branch ν V A) (fun d => reduction_posSemidef _ _ _)
    (fun d => reduction_trace _ _ _) (weight_nonneg ν), entropy_diagonal]
  rfl

/-- The gain of the first record, with and without the second one. -/
theorem gain_exchange (he : E ⊆ U) (hd : D ⊆ U \ E) (ha : A ⊆ U \ (E ∪ D)) :
    gain ν U E A ≤ shannon ν D - ∑ e : Pattern E, weight ν e * shannon (PinnedLaw ν e) D +
      ∑ d : Pattern D, weight ν d * gain (PinnedLaw ν d) (U \ D) E A := by
  obtain ⟨hd', hed⟩ := Finset.subset_sdiff.mp hd
  have hA : A ⊆ (U \ E) \ D := by rwa [Finset.sdiff_sdiff_left', ← Finset.sdiff_union_distrib]
  have hA' : A ⊆ U \ D := hA.trans (Finset.sdiff_subset_sdiff Finset.sdiff_subset (Finset.Subset.refl D))
  have h := gain_mono (joint_posSemidef ν (U := U) (E := E) (D := D) (A := A))
    (joint_trace ν) (weight_nonneg ν)
  have hl (e : Pattern E) : traceLeft (joint ν U E D A e) = branch ν U A e := by
    rw [joint, traceLeft_register, average_branch (PinnedLaw ν e) hd hA]
    rfl
  have hr (e : Pattern E) : entropy (joint ν U E D A e) = shannon (PinnedLaw ν e) D +
      ∑ d : Pattern D, weight (PinnedLaw ν e) d *
        finiteEntropy (PinnedLaw (PinnedLaw ν e) d) ((U \ E) \ D) A := by
    rw [joint, entropy_reindex, entropy_branches]
  rw [joint_average ν he hd ha, traceLeft_register, average_branch ν hd' hA', entropy_reindex,
    entropy_branches] at h
  simp only [hl, hr, mul_add, Finset.sum_add_distrib] at h
  have hs : ∑ e : Pattern E, weight ν e * ∑ d : Pattern D, weight (PinnedLaw ν e) d *
        finiteEntropy (PinnedLaw (PinnedLaw ν e) d) ((U \ E) \ D) A =
      ∑ d : Pattern D, weight ν d * ∑ e : Pattern E, weight (PinnedLaw ν d) e *
        finiteEntropy (PinnedLaw (PinnedLaw ν d) e) ((U \ D) \ E) A := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    rw [← mul_assoc, ← mul_assoc, weight_swap ν hed.symm e d, pinned_swap ν hed.symm e d,
      show (U \ E) \ D = (U \ D) \ E by ext; simp only [Finset.mem_sdiff]; tauto]
  rw [hs] at h
  simp only [gain, mul_sub, Finset.sum_sub_distrib]
  unfold shannon at h ⊢
  unfold finiteEntropy at h ⊢
  unfold branch at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square
end
