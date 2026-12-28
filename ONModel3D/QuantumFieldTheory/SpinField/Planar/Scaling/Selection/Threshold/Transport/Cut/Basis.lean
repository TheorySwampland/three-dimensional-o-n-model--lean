module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Finsupp.Span

/-! Real heat steps with a total family of eigenspaces. A multiplier
can be specified just by its pairings with eigenvectors. A uniform
scalar bound then controls the physical norm of its output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut

open Module.End Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : E →L[ℝ] E}

structure Heat (T : E →L[ℝ] E) : Prop where
  symmetric : T.toLinearMap.IsSymmetric
  contraction : ‖T‖ ≤ 1
  total : Dense ((⨆ t : ℝ, eigenspace T.toLinearMap t : Submodule ℝ E) : Set E)

theorem Heat.of_compact [CompleteSpace E] (hs : T.toLinearMap.IsSymmetric)
    (hc : ‖T‖ ≤ 1) (ht : IsCompactOperator T) : Heat T := by
  refine ⟨hs,hc,dense_iff_closure_eq.mpr ?_⟩
  rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure,
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot ht hs,
    Submodule.bot_orthogonal_eq_top,Submodule.top_coe]

theorem Heat.range (h : Heat T) {t : ℝ} {e : E} (he : e ∈ eigenspace T.toLinearMap t)
    (hne : e ≠ 0) : t ∈ Icc (-1 : ℝ) 1 := by
  have hv : T e = t • e := mem_eigenspace_iff.mp he
  have hu := T.le_of_opNorm_le h.contraction e
  rw [hv,norm_smul,Real.norm_eq_abs] at hu
  exact abs_le.mp (le_of_mul_le_mul_right hu (norm_pos_iff.mpr hne))

def Acts (T : E →L[ℝ] E) (f : ℝ → ℝ) (u w : E) : Prop :=
  ∀ t : ℝ, ∀ e ∈ eigenspace T.toLinearMap t, ⟪w,e⟫_ℝ = f t * ⟪u,e⟫_ℝ

variable {f : ℝ → ℝ} {u w : E} {M : ℝ}

private theorem sum_bound (h : Heat T) (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, |f t| ≤ M)
    (s : Finset ℝ) (v : ∀ t, eigenspace T.toLinearMap t) :
    ‖∑ t ∈ s, f t • (v t : E)‖ ≤ M * ‖∑ t ∈ s, (v t : E)‖ := by
  have ho := h.symmetric.orthogonalFamily_eigenspaces
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have hs : ‖∑ t ∈ s, f t • (v t : E)‖ ^ 2 = ∑ t ∈ s, ‖f t • v t‖ ^ 2 :=
    ho.norm_sum (fun t => f t • v t) s
  have ht : ‖∑ t ∈ s, (v t : E)‖ ^ 2 = ∑ t ∈ s, ‖v t‖ ^ 2 := ho.norm_sum v s
  rw [hs,ht,Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases he : (v t : E) = 0
  · have hv : v t = 0 := Subtype.ext he
    simp [hv]
  rw [norm_smul,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hf t (h.range (v t).property he)) _) (sq_nonneg _)

theorem Acts.norm_le (hw : Acts T f u w) (h : Heat T) (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, |f t| ≤ M) : ‖w‖ ≤ M * ‖u‖ := by
  have hc : IsClosed {y : E | ⟪w,y⟫_ℝ ≤ M * ‖u‖ * ‖y‖} :=
    isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
  have hb : ⟪w,w⟫_ℝ ≤ M * ‖u‖ * ‖w‖ := by
    refine closure_minimal ?_ hc (h.total w)
    intro y hy
    obtain ⟨s,hs⟩ := Submodule.exists_finset_of_mem_iSup
      (fun t => eigenspace T.toLinearMap t) hy
    obtain ⟨v,rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
    have he : ⟪w,∑ t ∈ s, (v t : E)⟫_ℝ = ⟪u,∑ t ∈ s, f t • (v t : E)⟫_ℝ := by
      rw [inner_sum,inner_sum]
      exact Finset.sum_congr rfl fun t _ => (hw t _ (v t).property).trans
        (real_inner_smul_right _ _ _).symm
    change ⟪w,∑ t ∈ s, (v t : E)⟫_ℝ ≤ _
    rw [he,mul_comm M,mul_assoc]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (sum_bound h hM hf s v) (norm_nonneg _))
  rw [real_inner_self_eq_norm_sq,sq] at hb
  by_cases he : w = 0
  · rw [he,norm_zero]
    positivity
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut
