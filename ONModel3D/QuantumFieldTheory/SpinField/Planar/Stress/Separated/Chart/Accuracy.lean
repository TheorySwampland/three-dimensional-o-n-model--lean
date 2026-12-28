module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Approximation

/-!
# Uniform interpolation accuracy on compact sets

The degree and grid size may vary at fixed mesh. Working with every
smaller grid size makes the estimate stable under finite unions.
This permits uniform extrapolation from a compact interval of shifts.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric Filter Function QFTInfra.Foundation Finset
open scoped Topology


variable {n : ℕ}

theorem choose_ratio {D p : ℝ} (hD : 0 < D) (hp : 0 < p) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 / 2 ∧ D * q ≤ p := by
  refine ⟨min (1 / 2) (p / D), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hD).mp (min_le_right _ _)

/-- Accuracy with a fixed geometric rate, at every sufficiently small
box size and all degrees supported by the current mesh. -/
def Accuracy (a : ℕ → Spacing) (F : ℕ → (Fin n → Site) → ℝ) (K : Set (Config 2 n))
    (q : ℝ) : Prop :=
  ∃ s A : ℝ, 0 < s ∧ 0 ≤ A ∧
    ∀ᶠ k in atTop, ∀ x : Fin n → Site, position (a k) ∘ x ∈ K →
      ∀ r : ℝ, 0 < r → r ≤ s → Geometric (a k) r A q (sample (a k) (F k) x)

variable {a : ℕ → Spacing} {F : ℕ → (Fin n → Site) → ℝ} {K L : Set (Config 2 n)} {q : ℝ}

theorem Accuracy.empty (a : ℕ → Spacing) (F : ℕ → (Fin n → Site) → ℝ) (q : ℝ) :
    Accuracy a F ∅ q := ⟨1, 0, one_pos, le_rfl, Eventually.of_forall fun _ _ h => h.elim⟩

theorem Accuracy.mono (h : Accuracy a F K q) (hL : L ⊆ K) : Accuracy a F L q := by
  obtain ⟨s, A, hs, hA, he⟩ := h
  exact ⟨s, A, hs, hA, he.mono fun _ hk x hx => hk x (hL hx)⟩

theorem Accuracy.union (h : Accuracy a F K q) (h' : Accuracy a F L q) (hq : 0 ≤ q) :
    Accuracy a F (K ∪ L) q := by
  obtain ⟨s, A, hs, hA, he⟩ := h
  obtain ⟨t, B, ht, hB, he'⟩ := h'
  refine ⟨min s t, max A B, lt_min hs ht, le_max_of_le_left hA, ?_⟩
  filter_upwards [he, he'] with k hk hk'
  rintro x (hx | hx) r hr hr'
  · exact (hk x hx r hr (hr'.trans (min_le_left _ _))).mono hA hq (le_max_left _ _) le_rfl
  · exact (hk' x hx r hr (hr'.trans (min_le_right _ _))).mono hB hq (le_max_right _ _) le_rfl

/-- Local estimates near each point of a compact set give a common
estimate on a full closed neighborhood. -/
theorem Accuracy.compact (hK : IsCompact K) (hq : 0 ≤ q)
    (h : ∀ y ∈ K, ∃ U ∈ 𝓝 y, Accuracy a F U q) :
    ∃ δ : ℝ, 0 < δ ∧ Accuracy a F (cthickening δ K) q := by
  have hopen : ∃ U, IsOpen U ∧ K ⊆ U ∧ Accuracy a F U q := by
    refine hK.induction_on (p := fun L => ∃ U, IsOpen U ∧ L ⊆ U ∧ Accuracy a F U q)
      ⟨∅, isOpen_empty, Set.Subset.rfl, empty _ _ _⟩ ?_ ?_ ?_
    · rintro L M hLM ⟨U, hU, hsub, hA⟩
      exact ⟨U, hU, hLM.trans hsub, hA⟩
    · rintro L M ⟨U, hU, hsub, hA⟩ ⟨V, hV, hsub', hB⟩
      exact ⟨U ∪ V, hU.union hV, Set.union_subset_union hsub hsub', hA.union hB hq⟩
    · intro y hy
      obtain ⟨U, hU, hA⟩ := h y hy
      exact ⟨interior U, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hU),
        interior U, isOpen_interior, Set.Subset.rfl, hA.mono interior_subset⟩
  obtain ⟨U, hU, hsub, hA⟩ := hopen
  obtain ⟨δ, hδ, hδ'⟩ := hK.exists_cthickening_subset_open hU hsub
  exact ⟨δ, hδ, hA.mono hδ'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end
