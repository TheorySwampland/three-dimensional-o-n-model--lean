module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Filter

/-! The fixed space of a continuous spectral cutoff includes its
lower energy endpoint. It can be computed on the finite-dimensional
span of the filtered preparations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module.End Selection.Threshold Selection.Threshold.Transport
open scoped InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T A : E →L[ℝ] E} {L M : ℝ} {C : Submodule ℝ E} {u : I → E}

theorem cutoff_lt (h : L < M) {t : ℝ} (ht : t < Real.exp (-L)) : cutoff L M t < 1 := by
  have hp := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg h))
  refine min_lt_of_right_lt ((div_lt_one hp).mpr (max_lt hp ?_))
  linarith

theorem cutoff_fixed [FiniteDimensional ℝ (band T L)] (h : L < M) (ht : Cut.Heat T)
    (ha : Cut.FilterMap T (band T M) (cutoff L M) A) :
    LinearMap.ker (LinearMap.id - A.toLinearMap) = band T L := by
  have hb : band T L ≤ LinearMap.ker (LinearMap.id - A.toLinearMap) := by
    refine iSup_le fun e v hv => ?_
    change v - A v = 0
    rw [ha.eigen _ v hv, cutoff_one h e.property, one_smul, sub_self]
  refine le_antisymm (fun v hv => ?_) hb
  let w := v - (band T L).starProjection v
  have hp := (band T L).starProjection_apply_mem v
  have hw : A w = w :=
    (sub_eq_zero.mp (show w - A w = 0 from
      (LinearMap.ker (LinearMap.id - A.toLinearMap)).sub_mem hv (hb hp))).symm
  have hz : Cut.Acts T (fun _ => 0) w w := by
    intro t e he
    rw [zero_mul]
    rcases le_or_gt (Real.exp (-L)) t with ht' | ht'
    · rw [real_inner_comm]
      exact (band T L).sub_starProjection_mem_orthogonal v e (Cut.band_support T ht' he)
    have hs := ha.acts w t e he
    rw [hw] at hs
    exact (mul_eq_zero.mp (show (1 - cutoff L M t) * ⟪w,e⟫_ℝ = 0 by
      rw [sub_mul, one_mul, ← hs, sub_self])).resolve_left (sub_pos.mpr (cutoff_lt h ht')).ne'
  have hn := hz.norm_le ht (le_refl (0 : ℝ)) (by simp)
  rw [zero_mul] at hn
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hn)).symm ▸ hp

theorem cutoff_kernel [CompleteSpace E] [FiniteDimensional ℝ (band T L)]
    [FiniteDimensional ℝ (band T M)] (h : L < M) (ht : Cut.Heat T)
    (ha : Cut.FilterMap T (band T M) (cutoff L M) A)
    (hc : IsClosed (C : Set E)) (hi : ∀ v ∈ C, T v ∈ C)
    (hu : ∀ i, u i ∈ C) (hs : Separates C u) :
    span ℝ (range fun i => A (u i)) ⊓ LinearMap.ker (LinearMap.id - A.toLinearMap) =
      low T C L := by
  let W := span ℝ (range fun i => A (u i))
  have : FiniteDimensional ℝ W := ha.finite u
  have hw : W ≤ C := by
    refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (ha.acts _).mem ht (cutoff_continuous L M) hc hi (hu i)
  have hmap : C ≤ W.comap A.toLinearMap := by
    rw [← hs.closed_span hc hu]
    refine topologicalClosure_minimal _ (span_le.mpr ?_)
      (W.isClosed_of_finiteDimensional.preimage A.continuous)
    rintro _ ⟨i,rfl⟩
    exact subset_span (mem_range_self i)
  have hk := cutoff_fixed h ht ha
  refine le_antisymm (inf_le_inf hw hk.le) ?_
  intro v hv
  have hm : A v ∈ W := hmap hv.1
  have he : v - A v = 0 := hk.ge hv.2
  exact ⟨(sub_eq_zero.mp he).symm ▸ hm, hk.ge hv.2⟩

theorem residual_acts (ha : Cut.FilterMap T (band T M) (cutoff L M) A) (v : E) :
    Cut.Acts T (fun t => cutoff L M t - cutoff L M t * cutoff L M t)
      v ((LinearMap.id - A.toLinearMap : E →ₗ[ℝ] E) (A v)) := by
  intro t e he
  change ⟪A v - A (A v),e⟫_ℝ = _
  rw [inner_sub_left, ha.acts (A v) t e he, ha.acts v t e he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
