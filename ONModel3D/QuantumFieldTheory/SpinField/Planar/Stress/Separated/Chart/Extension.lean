module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart

/-!
# From lattice cut disks to a bounded holomorphic chart

Choose the degree proportional to reciprocal spacing. On each
compact set of distinct configurations the radius and bound are
uniform and the lattice errors are exponentially small.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric Filter Function QFTInfra.Foundation OrderedPhase Finset
open scoped Topology
open Difference


variable {n : ℕ} {a : ℕ → Spacing} {F : ℕ → (Fin n → Site) → ℝ}
    {K : Set (Config 2 n)}

theorem CutFamily.bounded_on_grid (hc : CutFamily a F) (hK : IsCompact K)
    (hi : ∀ y ∈ K, Injective y) :
    ∃ η M : ℝ, 0 < η ∧ 0 ≤ M ∧
      ∀ᶠ k in atTop, ∀ x : Fin n → Site, position (a k) ∘ x ∈ K →
        ∀ z : Coord n → ℂ, (∀ i, z i ∈ Grid (a k) η) → ‖sample (a k) (F k) x z‖ ≤ M := by
  obtain ⟨η, hη, hsub⟩ := hK.exists_cthickening_subset_open (isOpen_injective_config n)
    (fun y hy => hi y hy)
  obtain ⟨R, M, hR, hM, he⟩ :=
    hc _ (hK.cthickening (r := η)) (fun _ hy => hsub hy) 1 one_pos
  refine ⟨η, M, hη, hM, ?_⟩
  filter_upwards [he] with k hk
  intro x hx z hz
  have hm := mem_cthickening_of_dist_le _ _ _ _ hx (displacement_dist x hη.le hz)
  rw [sample, Complex.norm_real, Real.norm_eq_abs]
  exact (hk _ hm (.axis 0) ∅ (by simp)).bound hR

/-- Exponential nodal accuracy on each compact set of distinct points. -/
theorem CutFamily.exponential (hc : CutFamily a F) (ha : Vanishing a)
    (hK : IsCompact K) (hi : ∀ y ∈ K, Injective y) :
    ∃ r M c : ℝ, 0 < r ∧ 0 ≤ M ∧ 0 < c ∧
      ∀ᶠ k in atTop, ∀ x : Fin n → Site, position (a k) ∘ x ∈ K →
        HasChart (a k) (F k) x r M (M * Real.exp (-c / (a k).val)) := by
  have hD := dimensionCost_pos (Coord n)
  obtain ⟨q, hq, _, hq'⟩ := choose_ratio hD (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ, hδ, s, A, hs, hA, he⟩ := Accuracy.compact hK hq.le
    (fun y hy => hc.local_accuracy (hi y hy) hq)
  obtain ⟨η, M, hη, hM, hb⟩ := hc.bounded_on_grid hK hi
  let r := min s η
  have hr : 0 < r := lt_min hs hη
  let C := max (dimensionCost (Coord n) * (M + A)) (2 * A)
  have hC : 0 ≤ C := le_max_of_le_right (by positivity)
  refine ⟨r, C, r * Real.log 2, hr, hC,
    mul_pos hr (Real.log_pos (by norm_num)), ?_⟩

  filter_upwards [he, hb, ha.eventually_le_const hr] with k hk hk' hk''
  intro x hx
  have hx' : position (a k) ∘ x ∈ cthickening δ K :=
    mem_cthickening_of_dist_le _ _ δ _ hx (by rw [dist_self]; exact hδ.le)
  have hg := hk x hx' r hr (min_le_left _ _)
  have hb' (z : Coord n → ℂ) (hz : ∀ i, z i ∈ Grid (a k) r) :
      ‖sample (a k) (F k) x z‖ ≤ M :=
    hk' x hx z (fun i => ⟨(hz i).1, (hz i).2.trans (min_le_right _ _)⟩)
  obtain ⟨P, hd, hP, hP'⟩ := hg.hasChart hA hq.le hq' hM hb' hk''
  exact ⟨P, hd, fun z hz => (hP z hz).trans (le_max_left _ _),
    fun v hv => (hP' v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le)⟩

/-- Bounded cut disks alone supply the charts needed for separated
differences and for analytic regularity of the limiting kernel. -/
theorem CutFamily.hasCharts (hc : CutFamily a F) (ha : Vanishing a) :
    HasCharts a F :=
  hasCharts_of_exp ha fun _ hK hi => hc.exponential ha hK hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end
