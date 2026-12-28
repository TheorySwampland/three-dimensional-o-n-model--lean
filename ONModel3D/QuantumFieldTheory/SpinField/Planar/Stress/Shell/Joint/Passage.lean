module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Layout

/-!
# Nearest-neighbor separation along the arms

Only the part of each arm beyond the input section is used to identify
the conditional density. The full free arm is retained when estimating
the input marginal.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint

open Construction.WallGate

variable {K : Type} [Fintype K] {Ω Γ : Finset Site}
    {D S T : K → Finset Site} {C : K → ℝ} {β : ℝ}

/-- O is the open outer part of each arm. Its only neighbors inside the
ambient volume are in the same open part or on its input section. -/
structure Passage (Ω : Finset Site) (D S T O : K → Finset Site) : Prop where
  read : ∀ k, S k ⊆ O k
  inside : ∀ k, O k ⊆ D k
  separated : ∀ k, Disjoint (O k) (T k)
  neighbors : ∀ k, neighborhood (O k) ∩ Ω ⊆ O k ∪ T k

namespace Layout

variable {A : ℝ} {B P U : Finset Site}
    (L : Layout β A Ω B P U D S T) (hβ : 0 ≤ β) (o : ↥Ω)
    {O : K → Finset Site} (g : Passage Ω D S T O)

include L

omit [Fintype K] in
theorem subset_arm (k : K) : D k ⊆ Ω := L.family.contains (some k)

omit [Fintype K] in
theorem arms : Family Ω D T L.seam := by
  exact ⟨L.subset_arm, fun _ _ h => L.family.separated (Option.some_injective K |>.ne h),
    fun k => L.family.observed (some k), fun k => L.family.boundary (some k),
    fun k => L.family.disjoint (some k), fun k => L.family.inside (some k)⟩

include g

theorem outer_away : Disjoint (unionOf O) P := by
  refine Finset.disjoint_left.mpr fun x hx hp => ?_
  obtain ⟨k, hk⟩ := mem_unionOf.mp hx
  exact Finset.disjoint_left.mp (L.family.separated (show some k ≠ none by simp))
    (g.inside k hk) (L.family.observed none hp)

theorem outer_avoids_input : Disjoint (unionOf O) (unionOf T) := by
  refine Finset.disjoint_left.mpr fun x hx ht => ?_
  obtain ⟨k, hk⟩ := mem_unionOf.mp hx
  obtain ⟨j, hj⟩ := mem_unionOf.mp ht
  have he := L.arms.unique (g.inside k hk) (L.arms.observed j hj)
  exact Finset.disjoint_left.mp (g.separated k) hk (he.symm ▸ hj)

omit L in
theorem meeting {e : Site × Fin 3} (he : e.1 ∈ Ω ∧ target e ∈ Ω)
    (touch : e.1 ∈ unionOf O ∨ target e ∈ unionOf O) :
    ∃ k, e.1 ∈ O k ∪ T k ∧ target e ∈ O k ∪ T k := by
  have hin : ∃ k, e ∈ incidentBonds (O k) := by
    rcases touch with h | h
    · obtain ⟨k, hk⟩ := mem_unionOf.mp h
      exact ⟨k, mem_incident.mpr (Or.inl hk)⟩
    · obtain ⟨k, hk⟩ := mem_unionOf.mp h
      exact ⟨k, mem_incident.mpr (Or.inr hk)⟩
  obtain ⟨k, hk⟩ := hin
  have hu := endpoints_mem hk
  exact ⟨k, g.neighbors k (Finset.mem_inter.mpr ⟨hu.1, he.1⟩),
    g.neighbors k (Finset.mem_inter.mpr ⟨hu.2, he.2⟩)⟩

include hβ in
theorem agrees : Agree (first o) (last o) (XY.freeCoupling β Ω Ω) (retained β Ω D)
    (region Ω (unionOf O)) (region Ω (unionOf T)) := by
  refine ⟨region_disjoint (L.outer_avoids_input g), ?_, ?_⟩
  · intro e h
    by_cases he : e.val.1 ∈ Ω ∧ target e.val ∈ Ω
    · simp only [first, last, index, mem_region, dite_eq_left he.1, dite_eq_left he.2] at h
      obtain ⟨k, h₁, h₂⟩ := meeting g he h
      have ha : O k ∪ T k ⊆ D k := Finset.union_subset (g.inside k) (L.arms.observed k)
      rw [L.arms.retained_eq β e (ha h₁), XY.freeCoupling, XY.freeCoupling,
        ite_eq_left he, ite_eq_left ⟨ha h₁, ha h₂⟩]
    · refine le_antisymm ?_ (L.arms.retained_le hβ e)
      rw [XY.freeCoupling, ite_eq_right he]
      exact Finset.sum_nonneg fun _ _ => XY.freeCoupling_nonneg hβ _ _ _
  · intro e h hn
    have he : e.val.1 ∈ Ω ∧ target e.val ∈ Ω := by_contra fun h => hn (ite_eq_right h)
    simp only [first, last, index, mem_region, dite_eq_left he.1, dite_eq_left he.2,
      Finset.mem_union] at h ⊢
    obtain ⟨k, h₁, h₂⟩ := meeting g he h
    have ha : O k ∪ T k ⊆ unionOf O ∪ unionOf T :=
      Finset.union_subset_union (fun _ hi => mem_unionOf.mpr ⟨k, hi⟩)
        (fun _ hi => mem_unionOf.mpr ⟨k, hi⟩)
    exact ⟨Finset.mem_union.mp (ha h₁), Finset.mem_union.mp (ha h₂)⟩

end Layout

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
