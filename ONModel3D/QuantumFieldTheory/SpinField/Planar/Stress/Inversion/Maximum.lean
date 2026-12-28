module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Monotone
import Mathlib.Topology.Order.Compact

/-! A maximum principle for nonnegative geometrically convex functions.
Small values along any positive sequence approaching zero imply small
values at every sufficiently small radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear

open Filter
open scoped Topology

variable {f : ℝ → ℝ}

/-- Reflect a maximizing point geometrically in whichever endpoint
keeps its partner in the interval. -/
theorem GeometricConvex.interval_max (hc : GeometricConvex f)
    (hn : ∀ r : ℝ, 0 < r → r < 1 → 0 ≤ f r)
    (hf : ContinuousOn f (Set.Ioo 0 1)) {a b x : ℝ} (ha : 0 < a) (hb : b < 1)
    (hx : x ∈ Set.Icc a b) : f x ≤ max (f a) (f b) := by
  have hs : Set.Icc a b ⊆ Set.Ioo 0 1 :=
    fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ (hf.mono hs)
  refine (hmax hx).trans ?_
  have ht₀ := (hs ht).1
  have hb₀ : 0 < b := ht₀.trans_le ht.2
  have ha₁ : a < 1 := ht.1.trans_lt (hs ht).2
  rcases (hn t ht₀ (hs ht).2).eq_or_lt with he | he
  · rw [← he]
    exact (hn a ha ha₁).trans (le_max_left _ _)
  apply le_of_mul_le_mul_right _ he
  rw [← sq]
  rcases le_total (t ^ 2) (a * b) with h | h
  · have hz : t ^ 2 / a ∈ Set.Icc a b := by
      refine ⟨(le_div_iff₀ ha).mpr ?_, (div_le_iff₀ ha).mpr ?_⟩
      · rw [← sq]
        exact pow_le_pow_left₀ ha.le ht.1 2
      · rwa [mul_comm b]
    refine (hc a ha ha₁ _ (hs hz).1 (hs hz).2 t ht₀ ?_).trans ?_
    · rw [mul_div_cancel₀ _ ha.ne']
    · exact mul_le_mul (le_max_left _ _) (hmax hz) (hn _ (hs hz).1 (hs hz).2)
        ((hn _ ha ha₁).trans (le_max_left _ _))
  · have hz : t ^ 2 / b ∈ Set.Icc a b := by
      refine ⟨(le_div_iff₀ hb₀).mpr h, (div_le_iff₀ hb₀).mpr ?_⟩
      rw [← sq]
      exact pow_le_pow_left₀ ht₀.le ht.2 2
    refine (hc b hb₀ hb _ (hs hz).1 (hs hz).2 t ht₀ ?_).trans ?_
    · rw [mul_div_cancel₀ _ hb₀.ne']
    · exact mul_le_mul (le_max_right _ _) (hmax hz) (hn _ (hs hz).1 (hs hz).2)
        ((hn _ hb₀ hb).trans (le_max_right _ _))

theorem GeometricConvex.limit_zero_of_seq (hc : GeometricConvex f)
    (hn : ∀ r : ℝ, 0 < r → r < 1 → 0 ≤ f r)
    (hf : ContinuousOn f (Set.Ioo 0 1)) {α : Type*} {l : Filter α} [l.NeBot] {s : α → ℝ}
    (hs : Tendsto s l (𝓝[>] 0)) (hz : Tendsto (fun n => f (s n)) l (𝓝 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    exact ha.trans_le (hn x hx.1 hx.2)
  intro ε hε
  have hε' := hz.eventually (gt_mem_nhds hε)
  obtain ⟨j, hj, hj'⟩ := ((hs.eventually (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).and hε').exists
  filter_upwards [Ioo_mem_nhdsGT hj.1] with x hx
  obtain ⟨i, hi, hi'⟩ := ((hs.eventually (Ioo_mem_nhdsGT hx.1)).and hε').exists
  exact (hc.interval_max hn hf hi.1 hj.2 ⟨hi.2.le, hx.2.le⟩).trans_lt (max_lt hi' hj')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear
end
