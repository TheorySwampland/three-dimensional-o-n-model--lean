module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Filter

/-! In a heat-invariant sector the closed low band is the direct sum
of the strictly lower energies and the endpoint eigenspace. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Selection.Threshold Selection.Threshold.Transport
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {C : Submodule ℝ E} {L : ℝ}

theorem low_split [FiniteDimensional ℝ (band T L)]
    (ht : Cut.Heat T) (hc : ∀ v ∈ C, T v ∈ C) :
    low T C L = layer T C (Iio L) ⊔ (C ⊓ level T L) := by
  refine le_antisymm ?_ (sup_le (le_inf inf_le_left (layer_le_band T C Iio_subset_Iic_self))
    (inf_le_inf_left C (level_le_band le_rfl)))
  let B := layer T C (Iic L)
  let W := layer T C (Iio L) ⊔ (C ⊓ level T L)
  let : FiniteDimensional ℝ (layer T C (Iic L)) := low_finite T C L
  obtain ⟨b,e,he⟩ := energy_basis (D := Iic L) ht hc
  have hle : ⊤ ≤ W.comap B.subtype := by
    rw [← b.toBasis.span_eq]
    refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change (b i).val ∈ W
    obtain ⟨hi,_,hv⟩ := he i
    rcases (mem_Iic.mp hi).eq_or_lt with hi | hi
    · rw [hi] at hv
      exact le_sup_right (a := layer T C (Iio L)) (b := C ⊓ level T L) ⟨(b i).property.1,hv⟩
    · have hv' : (b i).val ∈ layer T C (Iio L) :=
        ⟨(b i).property.1,(le_iSup (fun d : Iio L => level T d) ⟨e i,hi⟩) hv⟩
      exact (show layer T C (Iio L) ≤ W from le_sup_left) hv'
  intro v hv
  exact hle (show (⟨v,hv⟩ : B) ∈ ⊤ from trivial)

theorem low_rank [FiniteDimensional ℝ (band T L)]
    (ht : Cut.Heat T) (hc : ∀ v ∈ C, T v ∈ C) :
    finrank ℝ (low T C L) =
      finrank ℝ (layer T C (Iio L)) + finrank ℝ ↥(C ⊓ level T L) := by
  let := layer_finite T C (D := Iio L) Iio_subset_Iic_self
  let : FiniteDimensional ℝ ↥(C ⊓ level T L) :=
    finiteDimensional_of_le (S₂ := band T L) (inf_le_right.trans (level_le_band le_rfl))
  have ho : (⨆ d : Iio L, level T d) ≤ (level T L)ᗮ := by
    refine iSup_le fun d => ?_
    exact ht.symmetric.orthogonalFamily_eigenspaces.pairwise
      (Real.exp_lt_exp.mpr (neg_lt_neg (mem_Iio.mp d.property))).ne'
  have hd : layer T C (Iio L) ⊓ (C ⊓ level T L) = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => ?_
    exact inner_self_eq_zero.mp ((ho hv.1.2) v hv.2.2)
  rw [low_split ht hc, ← finrank_sup_add_finrank_inf_eq, hd, finrank_bot, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
