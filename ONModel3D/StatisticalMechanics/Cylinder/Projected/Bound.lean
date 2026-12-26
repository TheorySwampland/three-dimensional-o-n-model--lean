module

public import ONModel3D.StatisticalMechanics.Cylinder.Projected.Definition
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Tactic

/-! The trace of a contraction on a finite-dimensional complex normed
space has absolute value at most the dimension. This gives a summable
majorant independent of both the group element and the translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Projected

open Module
open LinearMap (trace)
open Spectral (level)

theorem sum_le_card (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ ≤ 1) : ‖s.sum‖ ≤ (s.card : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_comm (s.card : ℝ)]
    exact (norm_add_le _ _).trans (add_le_add (h _ (Multiset.mem_cons_self _ _))
      (ih fun w hw => h w (Multiset.mem_cons_of_mem hw)))

theorem trace_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) (h : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ‖trace ℂ V A‖ ≤ (finrank ℂ V : ℝ) := by
  have hs := IsAlgClosed.splits A.charpoly
  rw [End.trace_eq_sum_roots_charpoly_of_splits hs,← A.charpoly_natDegree,
    hs.natDegree_eq_card_roots]
  refine sum_le_card _ fun z hz => ?_
  have he := (End.hasEigenvalue_iff_isRoot_charpoly A z).mpr
    ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz)
  obtain ⟨x,hx⟩ := he.exists_hasEigenvector
  have hx' := h x
  rw [hx.apply_eq_smul,norm_smul] at hx'
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx.2)).mp (by simpa using hx')

variable {N d L : ℕ+} {R : Action N d} {β b E : ℝ}

theorem character_le (hR : IsType R) (g : GroupO N) :
    ‖trace ℂ _ (R g)‖ ≤ (d.val : ℝ) := by
  have h := trace_le (R g) (fun x => (hR.2.2 g x).le)
  simpa only [Carrier,finrank_euclideanSpace_fin] using h

theorem contraction (g : GroupO N) (y : Square L) (v : level N L β b E) :
    ‖(Character.action N L β b E g * Copy.pull N L β b E y) v‖ ≤ ‖v‖ := by
  rw [Copy.action_mul_pull]
  change ‖(Spectral.block _ (Copy.combined_preserving g y) (Copy.kernel_combined β g y) b E v).val‖ ≤ ‖v.val‖
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro s
  rw [Spectral.block_apply]
  exact ContinuousMap.norm_coe_le_norm _ _

theorem summand_le (hb : 0 < b) (hR : IsType R) (g : GroupO N) (y : Square L) :
    ‖summand β b R E g y‖ ≤ d.val * (finrank ℂ (level N L β b E) : ℝ) := by
  have := Spectral.finite_level N L β hb E
  rw [summand,norm_mul,RCLike.norm_conj]
  exact mul_le_mul (character_le hR g)
    (trace_le (V := level N L β b E) _ (contraction g y)) (norm_nonneg _) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Projected
end
