module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Algebra.Support

/-! Continuous compactly supported weights detect a continuous
coefficient at any interior point of a compact window. The test may
change sign, so it can include the coefficient itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open MeasureTheory
open scoped Topology

theorem localize {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [Measure.IsOpenPosMeasure μ]
    [IsFiniteMeasureOnCompacts μ] {S : Set X} {x : X} {f : X → ℝ}
    (hs : IsCompact S) (hx : x ∈ interior S) (hf : ContinuousOn f S)
    (h : ∀ κ : X → ℝ, Continuous κ → tsupport κ ⊆ interior S →
      (∫ y in S, κ y * f y ∂μ) = 0) : f x = 0 := by
  have hc : IsCompact (closure (interior S)) :=
    hs.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hs.isClosed)
  obtain ⟨g,hg,h1,hg'⟩ := exists_tsupport_one_of_isOpen_isClosed isOpen_interior hc
    (isClosed_singleton (x := x)) (Set.singleton_subset_iff.mpr hx)
  have hw {u : X → ℝ} (hu : Continuous u) (hy : tsupport u ⊆ interior S) :
      Continuous (u*f) ∧ tsupport (u*f) ⊆ interior S := by
    have ht : tsupport (u*f) ⊆ interior S := tsupport_mul_subset_left.trans hy
    exact ⟨continuous_of_tsupport fun y h => hu.continuousAt.mul
      (hf.continuousAt (mem_interior_iff_mem_nhds.mp (ht h))),ht⟩
  obtain ⟨hv,hv'⟩ := hw g.continuous hg
  obtain ⟨ht,ht'⟩ := hw hv hv'
  have hk : HasCompactSupport (⇑g*f*f) :=
    hs.of_isClosed_subset (isClosed_tsupport _) (ht'.trans interior_subset)
  have hn : 0 ≤ ⇑g*f*f := by
    intro y
    change 0 ≤ g y * f y * f y
    rw [mul_assoc]
    exact mul_nonneg (hg' y).1 (mul_self_nonneg _)
  by_contra hy
  have hp := ht.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μ) hk hn
    (x := x) (by
      have hx' : g x = 1 := h1 (Set.mem_singleton x)
      exact mul_ne_zero (mul_ne_zero (hx' ▸ one_ne_zero) hy) hy)
  have hz := h _ hv hv'
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at hz
  · exact hp.ne' hz
  intro y hys
  by_contra hne
  exact hys (interior_subset (ht' (subset_closure
    (show y ∈ Function.support (⇑g*f*f) from hne))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
