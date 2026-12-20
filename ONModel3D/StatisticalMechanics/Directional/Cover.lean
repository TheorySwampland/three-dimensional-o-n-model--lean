module

public import ONModel3D.StatisticalMechanics.Directional.Fiber
import Mathlib.Algebra.BigOperators.Field

/-! Finite continuous partitions of the projected spin, ising-ii/random.md,
lines 60–73. Compactness in the pair of direction and spin gives one finite
set of centers for all directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

structure Cover (N : ℕ+) (δ : ℝ) where
  points : Finset (Spin N)
  nonempty : points.Nonempty
  q : Spin N → ↥points → Spin N → ℝ
  continuous : ∀ e i, Continuous (q e i)
  nonneg : ∀ e i s, 0 ≤ q e i s
  sum : ∀ e s, ∑ i, q e i s = 1
  center : ∀ e (i : ↥points), 0 < q e i i.val
  near : ∀ e i s, 0 < q e i s → ‖foot e s - foot e i.val‖ ≤ δ
  depends : ∀ e i s t, foot e s = foot e t → q e i s = q e i t

theorem exists_cover (N : ℕ+) {δ : ℝ} (hd : 0 < δ) : Nonempty (Cover N δ) := by
  let U (t : Spin N) := {p : Spin N × Spin N | ‖foot p.1 p.2 - foot p.1 t‖ < δ/2}
  have ho (t) : IsOpen (U t) := by
    have hc : Continuous (fun p : Spin N × Spin N => foot p.1 t) :=
      (continuous_foot_uncurry N).comp (continuous_fst.prodMk continuous_const)
    exact isOpen_lt ((continuous_foot_uncurry N).sub hc).norm continuous_const
  have hu : Set.univ ⊆ ⋃ t, U t := by
    intro p _
    refine Set.mem_iUnion.mpr ⟨p.2, ?_⟩
    simpa [U] using half_pos hd
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U ho hu
  have close (e s : Spin N) : ∃ i : ↥S, ‖foot e s - foot e i.val‖ < δ/2 := by
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ (e,s)))
    obtain ⟨hi, h⟩ := Set.mem_iUnion.mp ht
    exact ⟨⟨t, hi⟩, h⟩
  obtain ⟨s₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (sphereLaw N)
  obtain ⟨i₀, _⟩ := close s₀ s₀
  let w (e : Spin N) (i : ↥S) (s : Spin N) := max 0 (δ/2 - ‖foot e s - foot e i.val‖)
  let Z (e s : Spin N) := ∑ i : ↥S, w e i s
  have hw (e i) : Continuous (w e i) :=
    continuous_const.max (continuous_const.sub ((continuous_foot e).sub continuous_const).norm)
  have hz (e s) : 0 < Z e s := by
    obtain ⟨i, hi⟩ := close e s
    exact Finset.sum_pos' (fun _ _ => le_max_left _ _)
      ⟨i, Finset.mem_univ _, (sub_pos.mpr hi).trans_le (le_max_right _ _)⟩
  refine ⟨⟨S, ⟨i₀.val, i₀.property⟩, fun e i s => w e i s / Z e s, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun e i => (hw e i).div (continuous_finsetSum _ fun j _ => hw e j)
      (fun s => (hz e s).ne')
  · exact fun e i s => div_nonneg (le_max_left _ _) (hz e s).le
  · intro e s
    rw [← Finset.sum_div]
    exact div_self (hz e s).ne'
  · intro e i
    refine div_pos ?_ (hz e i.val)
    simp only [w, sub_self, norm_zero, sub_zero]
    exact (half_pos hd).trans_le (le_max_right _ _)
  · intro e i s h
    by_contra! hn
    have he : w e i s = 0 := max_eq_left (sub_nonpos.mpr ((half_lt_self hd).trans hn).le)
    simp [he] at h
  · intro e i s t h
    simp only [Z, w, h]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
end
