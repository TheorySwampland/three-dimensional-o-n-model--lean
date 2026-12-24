module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Covariance
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.FluxHankel

/-! The twist symbols as regular tensors. After truncation to the punctured open
cube all symmetries hold at every momentum, and the diagonal and coordinate
mirrors give positive Hankel forms near the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory Set Ward
open scoped ComplexConjugate
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F : Fin 3 → Fin 3 → Momentum → ℂ}

/-- The real symbol tensor, set to zero off the punctured open cube. -/
def tensor (F : Fin 3 → Fin 3 → Momentum → ℂ) (k : Momentum) (i j : Fin 3) : ℝ :=
  (cut (F i j) k).re

/-- The periodic kernels including the phases of the bond midpoints. -/
def periodic (F : Fin 3 → Fin 3 → Momentum → ℂ) (i j : Fin 3) (k : Momentum) : ℂ :=
  phase (midpoint i j) k * cut (F i j) k

theorem tensor_off {k : Momentum} (hk : k ∉ interior zone \ {0}) (i j : Fin 3) :
    tensor F k i j = 0 := by rw [tensor, cut_off hk, Complex.zero_re]

theorem phase_conj (i j : Fin 3) (k : Momentum) :
    phase (midpoint j i) k = conj (phase (midpoint i j) k) := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, midpoint_swap]
  congr 1
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  push_cast
  ring

variable (h : HasTensor β ν T F) (hr : IsReflectionPositiveState ν.toMeasure)
  (hT : T.adjoint = -T)

include h hr hT

theorem tensor_eq (i j : Fin 3) {k : Momentum} (hk : k ∈ interior zone \ {0}) :
    (tensor F k i j : ℂ) = F i j k := by
  rw [tensor, cut_eq hk, h.real hr hT i j hk]

theorem tensor_symm (k : Momentum) (i j : Fin 3) : tensor F k i j = tensor F k j i := by
  by_cases hk : k ∈ interior zone \ {0}
  · rw [tensor, tensor, cut_eq hk, cut_eq hk, h.symm hr hT i j hk]
  · rw [tensor_off hk, tensor_off hk]

theorem tensor_turn (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (k : Momentum) (l m : Fin 3) :
    tensor F k (π l) (π m) = ε l * ε m * tensor F (turnMap π ε k) l m := by
  let e (i : Fin 3) : ℤ := if ε i = 1 then 1 else -1
  have he (i : Fin 3) : e i = 1 ∨ e i = -1 := by unfold e; split_ifs <;> simp
  have hc (i : Fin 3) : (e i : ℝ) = ε i := by
    rcases hε i with h | h
    · simp [e, h]
    · simp only [e, h]
      norm_num
  by_cases hk : k ∈ interior zone \ {0}
  · have hk' := turnMap_mem_punctured (π := π) hε hk
    have := h.turn hr hT π he l m hk
    simp only [hc] at this
    apply Complex.ofReal_injective
    push_cast
    rw [tensor_eq h hr hT _ _ hk, tensor_eq h hr hT _ _ hk', this]
    rw [← hc l, ← hc m]
    push_cast
    rfl
  · have hk' : turnMap π ε k ∉ interior zone \ {0} := by
      intro hm
      apply hk
      refine ⟨mem_interior_iff.mpr fun i => ?_, fun hz => hm.2 ?_⟩
      · have := mem_interior_iff.mp hm.1 (π.symm i)
        rwa [abs_turnMap hε, Equiv.apply_symm_apply] at this
      · rw [mem_singleton_iff.mp hz]
        funext i
        simp [turnMap]
    rw [tensor_off hk, tensor_off hk', mul_zero]

theorem tensor_closed (hg : IsGibbsState β ν) (k : Momentum) (j : Fin 3) :
    ∑ i, Real.sin (k i / 2) * tensor F k i j = 0 := by
  by_cases hk : k ∈ interior zone \ {0}
  · have := h.closed hr.stationary hg hT j hk
    simp only [← tensor_eq h hr hT _ _ hk] at this
    exact_mod_cast this
  · simp [tensor_off hk]

omit hT in
theorem regular_periodic {C : ℝ} (h₀ : 0 ≤ C)
    (hC : ∀ i j, ∀ k ∈ zone, k ≠ 0 → ‖F i j k‖ ≤ C) :
    RegularTensor (twist β ν T T) (periodic F) C where
  reads i j := reads_cut (h i j)
  measurable i j := (continuous_phase _).measurable.mul (measurable_cut (h i j).2.1)
  bound i j k := by
    rw [periodic, norm_mul, norm_phase, one_mul]
    exact norm_cut_le (hC i j) h₀ k
  hermitian i j k := by
    rw [periodic, periodic, map_mul, phase_conj]
    congr 1
    by_cases hk : k ∈ interior zone \ {0}
    · rw [cut_eq hk, cut_eq hk, h.swap hr.stationary i j hk]
    · rw [cut_off hk, cut_off hk, map_zero]
  continuousAt i j k hk := (continuous_phase _).continuousAt.mul (continuousAt_cut (h i j).2.1 hk)

theorem periodic_diagonal (i : Fin 3) (k : Momentum) :
    periodic F i i k = (tensor F k i i : ℂ) := by
  have hz : midpoint i i = 0 := by
    funext a
    simp [midpoint]
  rw [periodic, hz, phase_zero, one_mul]
  by_cases hk : k ∈ interior zone \ {0}
  · rw [cut_eq hk, tensor_eq h hr hT i i hk]
  · rw [cut_off hk, tensor_off hk, Complex.ofReal_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
