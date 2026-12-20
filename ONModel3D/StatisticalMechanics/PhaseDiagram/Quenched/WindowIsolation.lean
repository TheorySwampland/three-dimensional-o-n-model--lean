module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Exclusion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Blend

/-! Isolated marks in a finite lattice window, continuity/quenched.md,
lines 23–33. The quotient needs to distinguish the sites in the window
only. Disjointness of neighborhoods is tested on the original lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open scoped Classical

def conflict (U Λ : Finset Site) (a : Site) : Finset Site :=
  exclusion (neighborhood Λ) a ∩ U

def isolatedWindow (U Λ : Finset Site) (ω : Site → Option (Fin 3)) : Finset Site :=
  U.filter (Isolated (conflict U Λ) ω)

theorem isolatedWindow_subset (U Λ : Finset Site) (ω : Site → Option (Fin 3)) :
    isolatedWindow U Λ ω ⊆ U :=
  Finset.filter_subset _ _

theorem isolatedWindow_separated (U Λ : Finset Site) (ω : Site → Option (Fin 3)) :
    ∀ a ∈ isolatedWindow U Λ ω, ∀ c ∈ isolatedWindow U Λ ω, a ≠ c →
      ∀ x ∈ neighborhood Λ, ∀ y ∈ neighborhood Λ, a + x ≠ c + y := by
  intro a ha c hc hac x hx y hy he
  obtain ⟨_, ha'⟩ := Finset.mem_filter.mp ha
  obtain ⟨hcU, hc'⟩ := Finset.mem_filter.mp hc
  exact ha'.not_mem hc' (Finset.mem_inter.mpr
    ⟨mem_exclusion_iff.mpr ⟨hac.symm, x, hx, y, hy, he⟩, hcU⟩)

theorem card_isolatedWindow_le (U Λ : Finset Site) (ω : Site → Option (Fin 3)) :
    ((isolatedWindow U Λ ω).card : ℝ) ≤ ∑ a ∈ U, nonemptyMark (ω a) := by
  calc
    _ = ∑ _a ∈ isolatedWindow U Λ ω, (1 : ℝ) := by simp
    _ = ∑ a ∈ isolatedWindow U Λ ω, nonemptyMark (ω a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      exact (ite_eq_right (Finset.mem_filter.mp ha).2.1).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (isolatedWindow_subset U Λ ω)
      (fun _ _ _ => nonemptyMark_nonneg _)

theorem sum_mass_window_nonisolated_le {T : Type} [AddCommGroup T] [Fintype T]
    {π : Site →+ T} {U : Finset Site} {s : ℝ} {c : Fin 3 → ℝ}
    (Λ : Finset Site) (hp : Set.InjOn π (U : Set Site)) (hs : Valid s c) :
    (∑ ω, mass s c ω * ∑ a ∈ U, nonisolatedMark (conflict U Λ) (ω ∘ π) a) ≤
      (U.card : ℝ) * (((neighborhood Λ).card ^ 2 : ℕ) * (s * ∑ i, c i)^2) := by
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a ha => ?_
  have hc : (conflict U Λ a).card ≤ (neighborhood Λ).card ^ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_exclusion_le _ _)
  refine le_trans (Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (nonisolatedMark_le (conflict U Λ) (ω ∘ π) a)
      (mass_nonneg hs.nonneg hs.coeff hs.total ω)) ?_
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _b ∈ conflict U Λ a, (s * ∑ i, c i)^2 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      obtain ⟨he, hbU⟩ := Finset.mem_inter.mp hb
      exact sum_mass_pair_nonemptyMark s c (a := π a) (b := π b) fun h =>
        (mem_exclusion_iff.mp he).1 (hp ha hbU h).symm
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
