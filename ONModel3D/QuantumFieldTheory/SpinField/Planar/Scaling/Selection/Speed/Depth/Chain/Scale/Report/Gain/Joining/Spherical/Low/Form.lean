module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Label
public import Mathlib.Topology.Maps.Proper.Basic

/-! Test an entire finite input space through two scalar Gram matrices. Strict positivity is open even when the common input space is zero dimensional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low

open Filter
open Network.Flow.Cut (probe synth synth_apply expansion expansion_apply weighted)
open scoped Topology RealInnerProductSpace

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {u : ι → E} {a b : ℝ}

def quadratic (M : ι → ι → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, z i * (z j * M i j)

def Positive (M : ι → ι → ℝ) : Prop := ∀ z ≠ 0, 0 < quadratic M z

theorem positive_open (ι : Type) [Fintype ι] :
    IsOpen {M : ι → ι → ℝ | Positive M} := by
  let S := Metric.sphere (0 : ι → ℝ) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let Z := {p : (ι → ι → ℝ) × S | quadratic p.1 p.2.val ≤ 0}
  have hc : IsClosed Z := by
    have hf (i : ι) : Continuous fun p : (ι → ι → ℝ) × S => p.2.val i :=
      (continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)
    refine isClosed_le (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_) continuous_const
    exact (hf i).mul ((hf j).mul ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)))
  have he : {M : ι → ι → ℝ | Positive M} = (Prod.fst '' Z)ᶜ := by
    ext M
    constructor
    · intro h
      rintro ⟨⟨M',z⟩,hz,rfl⟩
      have hs : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
      exact (h z.val (norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero))).not_ge hz
    intro h z hz
    by_contra! hn
    have hs : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    refine h ⟨(M,⟨_,mem_sphere_zero_iff_norm.mpr hs⟩),?_,rfl⟩
    change quadratic M (‖z‖⁻¹ • z) ≤ 0
    have hr : quadratic M (‖z‖⁻¹ • z) = (‖z‖⁻¹)^2 * quadratic M z := by
      simp only [quadratic,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hr]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl

def matrix (T : E →L[ℝ] E) (a : ℝ) (u : ι → E) : ι → ι → ℝ :=
  fun i j => ⟪u i,T (u j)⟫ - a * ⟪u i,u j⟫

theorem form (T : E →L[ℝ] E) (a : ℝ) (u : ι → E) (z : ι → ℝ) :
    quadratic (matrix T a u) z = ⟪synth u z,T (synth u z)⟫ - a * ‖synth u z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,synth_apply,map_sum,sum_inner,sum_inner]
  simp only [quadratic,matrix,map_smul,inner_sum,real_inner_smul_left,
    real_inner_smul_right,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem diagonal {w : ι → ℝ} (he : ∀ j, T (u j) = w j • u j)
    (ho : Orthonormal ℝ u) (hw : ∀ j, a < w j) :
    Positive (matrix T a u) := by
  classical
  intro z hz
  have h : quadratic (matrix T a u) z = ∑ i, z i ^ 2 * (w i-a) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · unfold matrix
      rw [he,real_inner_smul_right,orthonormal_iff_ite.mp ho,ite_eq_left rfl]
      ring
    intro j _ hj
    unfold matrix
    rw [he,real_inner_smul_right,orthonormal_iff_ite.mp ho,ite_eq_right hj.symm]
    ring
  rw [h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hw i).le))
    ⟨j,Finset.mem_univ _,mul_pos (sq_pos_of_ne_zero hj) (sub_pos.mpr (hw j))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low
end
