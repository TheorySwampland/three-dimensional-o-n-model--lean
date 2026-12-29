module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Compact tests along one ultrafilter and small weighted exceptional sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Filter MeasureTheory Set
open scoped Topology ENNReal

variable {U : Ultrafilter ℕ}

/-- A bad point chosen at every bad index has a limit in the same compact set. -/
theorem compact_test {P : ℕ → ℝ → Prop} {K : Set ℝ} (hk : IsCompact K)
    (h : ∀ s ∈ K, ∀ x : ℕ → ℝ, Tendsto x U (𝓝 s) → ∀ᶠ i in U, P i (x i)) :
    ∀ᶠ i in U, ∀ s ∈ K, P i s := by
  classical
  by_contra hn
  have hb : ∀ᶠ i in U, ∃ s ∈ K, ¬ P i s := by
    filter_upwards [(not_eventually.mp hn).eventually] with i hi
    simpa using hi
  let x (i : ℕ) := if h : ∃ s ∈ K, ¬ P i s then h.choose else 0
  have hx : ∀ᶠ i in U, x i ∈ K ∧ ¬ P i (x i) := by
    filter_upwards [hb] with i hi
    simpa only [x, dite_eq_left hi] using hi.choose_spec
  obtain ⟨s,hs,ht⟩ := hk.ultrafilter_le_nhds' (U.map x) (hx.mono fun _ hi => hi.1)
  obtain ⟨i,⟨_,hi⟩,hp⟩ := (hx.and (h s hs x ht)).exists
  exact hi hp

theorem compact_good {u : ℝ → ℝ} (hu : Integrable u) (hp : ∀ x, 0 ≤ u x)
    {P : ℝ → Prop} (h : ∀ᵐ x, P x) {ε : ℝ} (he : 0 < ε) :
    ∃ K : Set ℝ, IsCompact K ∧ (∀ x ∈ K, P x) ∧ (∫ x in Kᶜ, u x) < ε := by
  let μ := volume.withDensity (fun x => ENNReal.ofReal (u x))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hu.2
  obtain ⟨N,hsub,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  obtain ⟨K,hk,hc,hε⟩ := hm.compl.exists_isCompact_sdiff_lt
    (measure_ne_top μ Nᶜ) (ENNReal.ofReal_pos.mpr he).ne'
  refine ⟨K,hc,fun x hx => Classical.byContradiction fun h' => hk hx (hsub h'),?_⟩
  have hN : μ N = 0 := withDensity_absolutelyContinuous _ _ hn
  have hK : μ Kᶜ < ENNReal.ofReal ε := by
    refine lt_of_le_of_lt (measure_mono (show Kᶜ ⊆ N ∪ (Nᶜ \ K) by grind)) ?_
    exact (measure_union_le _ _).trans_lt (by rwa [hN,zero_add])
  unfold μ at hK
  rw [withDensity_apply _ hc.measurableSet.compl,
      ← ofReal_integral_eq_lintegral_ofReal (hu.integrableOn (s := Kᶜ)) (Eventually.of_forall hp)] at hK
  exact (ENNReal.ofReal_lt_ofReal_iff he).mp hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
