module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Hankel
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fintype.BigOperators

/-! Real polarization in the two labels of a reflected pairing.
Two copies of a finite time list give the Hankel form for their sum. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter Set

theorem analytic_of_polarized {I : Type} [Fintype I] (H : I → I → ℝ → ℝ)
    (hs : ∀ i j t, 0 ≤ t → H i j t = H j i t)
    (hc : ∀ i j, ContinuousOn (H i j) (Ici 0))
    (hb : ∀ i j, ∃ B : ℝ, ∀ t, 0 ≤ t → |H i j t| ≤ B)
    (hp : ∀ (J : Type) [Fintype J] (c s : J → ℝ), (∀ j, 0 ≤ s j) → ∀ a : J → I,
      0 ≤ ∑ j, ∑ k, c j * c k * H (a j) (a k) (s j + s k))
    (i j : I) : AnalyticOnNhd ℝ (H i j) (Ioi 0) := by
  have hd (a : I) : AnalyticOnNhd ℝ (H a a) (Ioi 0) :=
    analyticOnNhd_of_hankel (fun J _ c s h => hp J c s h (fun _ => a)) (hc a a) (hb a a)
  let F (t : ℝ) := (H i i t + H i j t) + (H j i t + H j j t)
  have ha : AnalyticOnNhd ℝ F (Ioi 0) := by
    refine analyticOnNhd_of_hankel ?_ (((hc i i).add (hc i j)).add ((hc j i).add (hc j j))) ?_
    · intro J _ c s h
      have hu : ∀ a : J ⊕ J, 0 ≤ Sum.elim s s a := by
        intro a
        cases a <;> exact h _
      have hji (a b : J) : H j i (s a + s b) = H i j (s a + s b) :=
        hs j i _ (add_nonneg (h a) (h b))
      simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, F, mul_add,
        Finset.sum_add_distrib, hji] using
        hp (J ⊕ J) (Sum.elim c c) (Sum.elim s s) hu (Sum.elim (fun _ => i) (fun _ => j))
    · obtain ⟨A, hA⟩ := hb i i
      obtain ⟨B, hB⟩ := hb i j
      obtain ⟨C, hC⟩ := hb j i
      obtain ⟨D, hD⟩ := hb j j
      refine ⟨(A + B) + (C + D), fun t ht => ?_⟩
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (hA t ht) (hB t ht)))
        ((abs_add_le _ _).trans (add_le_add (hC t ht) (hD t ht))))
  refine AnalyticOnNhd.congr isOpen_Ioi (((ha.sub (hd i)).sub (hd j)).div_const (c := 2)) ?_
  intro t ht
  change (F t - H i i t - H j j t) / 2 = H i j t
  unfold F
  rw [hs j i t (le_of_lt ht)]
  ring

theorem eq_zero_on_pos_of_analytic {F : ℝ → ℝ} (ha : AnalyticOnNhd ℝ F (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hz : ∀ t : ℝ, 0 < t → t < r → F t = 0) :
    ∀ t : ℝ, 0 < t → F t = 0 := by
  have he : EqOn F 0 (Ioi 0) := by
    refine ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
      (mem_Ioi.mpr (half_pos hr)) ?_
    filter_upwards [Ioo_mem_nhds (half_pos hr) (half_lt_self hr)] with t ht
    exact hz t ht.1 ht.2
  exact fun _ ht => he (mem_Ioi.mpr ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
