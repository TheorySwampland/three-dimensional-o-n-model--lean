module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Split

/-! The open low band is already exhausted at a smaller energy.
The finite-dimensional eigenbasis also handles an empty band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {C : Submodule ℝ E} {L q : ℝ}

theorem low_le_below (h : q < L) : low T C q ≤ layer T C (Iio L) := by
  apply inf_le_inf_left
  exact iSup_le fun d => le_iSup (fun e : Iio L => level T e)
    ⟨d.val,lt_of_le_of_lt d.property h⟩

theorem low_eq_below [FiniteDimensional ℝ (band T L)] (h : q < L)
    (he : finrank ℝ (low T C q) = finrank ℝ (layer T C (Iio L))) :
    low T C q = layer T C (Iio L) := by
  let := layer_finite T C (D := Iio L) Iio_subset_Iic_self
  exact Submodule.eq_of_le_of_finrank_eq (low_le_below h) he

theorem gap_below [FiniteDimensional ℝ (band T L)]
    (ht : Cut.Heat T) (hc : ∀ v ∈ C, T v ∈ C) :
    ∃ q < L, low T C q = layer T C (Iio L) := by
  let B := layer T C (Iio L)
  let := layer_finite T C (D := Iio L) Iio_subset_Iic_self
  obtain ⟨b,e,he⟩ := energy_basis (D := Iio L) ht hc
  have hh : ∀ᶠ q in 𝓝[<] L, ∀ i, e i < q :=
    eventually_all.mpr fun i =>
      (eventually_gt_nhds (mem_Iio.mp (he i).1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨q,heq,hq⟩ := (hh.and self_mem_nhdsWithin).exists
  refine ⟨q,hq,le_antisymm (low_le_below hq) ?_⟩
  have hle : ⊤ ≤ (low T C q).comap B.subtype := by
    rw [← b.toBasis.span_eq]
    refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨(b i).property.1,level_le_band (heq i).le (he i).2.2⟩
  intro v hv
  exact hle (show (⟨v,hv⟩ : B) ∈ ⊤ from trivial)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
