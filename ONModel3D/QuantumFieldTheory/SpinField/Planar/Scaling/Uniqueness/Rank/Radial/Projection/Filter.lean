module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Energy

/-! # Continuous heat cutoff on a fixed finite band -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter
open scoped Topology InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C W : Submodule ℝ E} {u : I → E}

open Selection.Threshold Selection.Threshold.Transport Module.End

variable {T : E →L[ℝ] E} {D : Set ℝ}

variable {L M : ℝ}

def cutoff (L M t : ℝ) :=
  min 1 (max 0 (t - Real.exp (-M)) / (Real.exp (-L) - Real.exp (-M)))

theorem cutoff_continuous (L M : ℝ) : ContinuousOn (cutoff L M) (Icc (-1 : ℝ) 1) := by
  have h : Continuous (cutoff L M) :=
    continuous_const.min ((continuous_const.max (continuous_id.sub continuous_const)).div_const _)
  exact h.continuousOn

theorem cutoff_support {t : ℝ} (ht : cutoff L M t ≠ 0) : Real.exp (-M) ≤ t := by
  by_contra! h
  exact ht (by simp [cutoff,max_eq_left (sub_nonpos.mpr h.le)])

theorem cutoff_one (h : L < M) {d : ℝ} (hd : d ≤ L) :
    cutoff L M (Real.exp (-d)) = 1 := by
  have hp := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg h))
  refine min_eq_left ((one_le_div hp).mpr ?_)
  exact le_max_of_le_right (sub_le_sub (Real.exp_le_exp.mpr (neg_le_neg hd)) le_rfl)

abbrev low (T : E →L[ℝ] E) (C : Submodule ℝ E) (L : ℝ) : Submodule ℝ E :=
  C ⊓ band T L

theorem low_finite (T : E →L[ℝ] E) (C : Submodule ℝ E) (L : ℝ)
    [FiniteDimensional ℝ (band T L)] : FiniteDimensional ℝ (low T C L) :=
  finiteDimensional_of_le (S₂ := band T L) inf_le_right

theorem low_eq (h : L ≤ M) [FiniteDimensional ℝ (band T M)]
    (hd : finrank ℝ (low T C L) = finrank ℝ (low T C M)) :
    low T C L = low T C M := by
  let := low_finite T C M
  exact Submodule.eq_of_le_of_finrank_eq (inf_le_inf_left _ (band_mono h)) hd

theorem low_acts (h : L < M) (ht : Cut.Heat T) (hc : IsClosed (C : Set E))
    (hi : ∀ x ∈ C, T x ∈ C) (hg : low T C L = low T C M)
    [FiniteDimensional ℝ (band T M)] [FiniteDimensional ℝ (low T C L)]
    {v : E} (hv : v ∈ C) :
    Cut.Acts T (cutoff L M) v ((low T C L).starProjection v) := by
  obtain ⟨A,hA⟩ := ht.filter_band (L := M) (f := cutoff L M) fun _ => cutoff_support
  have hm : A v ∈ low T C L := by
    rw [hg]
    exact ⟨(hA.acts v).mem ht (cutoff_continuous L M) hc hi hv,hA.mem v⟩
  have ho : band T L ≤ (ℝ ∙ (v - A v))ᗮ := by
    refine iSup_le fun d y hy => ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_left,
      hA.acts v _ y hy,cutoff_one h d.property,one_mul,sub_self]
  have he : (low T C L).starProjection v = A v :=
    eq_starProjection_of_mem_of_inner_eq_zero hm fun _ hy =>
      mem_orthogonal_singleton_iff_inner_right.mp (ho hy.2)
  rw [he]
  exact hA.acts v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
