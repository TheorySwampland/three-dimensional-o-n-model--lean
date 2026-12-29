module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Period

/-! Along arbitrary filters, phase convergence is used together
with a genuine tail estimate. A single torus distinguishes two
compact regions, regardless of the total mass of the measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {k : ℕ}
    {P : ι → FiniteMeasure (Fin k → ℝ)} {μ : FiniteMeasure (Fin k → ℝ)}
    {E : Set (Fin k → ℝ)} {ε : ℝ}

def BoundedTail (l : Filter ι) (P : ι → FiniteMeasure (Fin k → ℝ)) : Prop :=
  ∀ ε > (0:ℝ), ∃ K : Set (Fin k → ℝ), IsCompact K ∧
    ∀ᶠ i in l, (P i).toMeasure.real Kᶜ < ε

theorem compact_comparison (h : WeakPhase l P μ) (hE : IsCompact E)
    (hε : 0 < ε) :
    ∀ᶠ i in l, (P i).toMeasure.real E < μ.toMeasure.real E + ε := by
  obtain ⟨K,hK,hc,_,hk⟩ := hE.isClosed.measurableSet.compl.exists_isCompact_isClosed_sdiff_lt
    (measure_ne_top μ.toMeasure _) (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨r,_,hr⟩ := period (hE.union hc)
  let S := reduce r '' E
  have hs : reduce r ⁻¹' S ⊆ E ∪ (Eᶜ \ K) := by
    intro x hx
    by_cases hx' : x ∈ E
    · exact .inl hx'
    refine .inr ⟨hx',fun h => ?_⟩
    obtain ⟨y,hy,he⟩ := hx
    have : y = x := hr (Or.inl hy) (Or.inr h) he
    exact hK h (this ▸ hy)
  have hu : μ.toMeasure.real (reduce r ⁻¹' S) < μ.toMeasure.real E + ε := by
    refine (measureReal_mono hs).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
    exact add_lt_add_right (ENNReal.toReal_lt_of_lt_ofReal hk) _
  filter_upwards [h.small (hE.image (continuous_reduce r)).isClosed hu] with i hi
  exact (measureReal_mono (subset_preimage_image _ _)).trans_lt hi

theorem closed_comparison (h : WeakPhase l P μ) (ht : BoundedTail l P)
    (hE : IsClosed E) (hε : 0 < ε) :
    ∀ᶠ i in l, (P i).toMeasure.real E < μ.toMeasure.real E + ε := by
  obtain ⟨K,hK,hk⟩ := ht _ (half_pos hε)
  have ha := compact_comparison h (hK.inter_right hE) (half_pos hε)
  have hs : E ⊆ (K ∩ E) ∪ Kᶜ := by
    intro x hx
    by_cases h : x ∈ K
    · exact .inl ⟨h,hx⟩
    exact .inr h
  filter_upwards [hk,ha] with i hi h₁
  refine (measureReal_mono hs).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  have h₂ : μ.toMeasure.real (K ∩ E) ≤ μ.toMeasure.real E :=
    measureReal_mono inter_subset_right
  linarith only [hi,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
