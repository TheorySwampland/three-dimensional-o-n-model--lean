module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Exchange

/-! Updating a single disjoint slab changes only its own loss and
middle row in the six-panel test, os/vector/surface.md, lines 54–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

variable {N : ℕ+} {β : ℝ} {p : Side → Panel} {s : Finset Side} {i : Side}

private theorem outside_other (hd : Pairwise (fun i j => Disjoint (p i).slab (p j).slab))
    {j : Side} (hne : i ≠ j) {x : Site} (hx : x ∈ (p j).slab) :
    x ∉ (p i).interior :=
  fun h => Finset.disjoint_left.mp (hd hne) ((p i).interior_subset h) hx

private theorem outside_centers (hd : Pairwise (fun i j => Disjoint (p i).slab (p j).slab))
    (hi : i ∉ s) {x : Site} (hx : x ∈ centersOf p s) : x ∉ (p i).interior := by
  obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
  exact outside_other hd (ne_of_mem_of_not_mem hj hi).symm
    ((p j).interior_subset ((p j).center_subset hx))

theorem stage_insert (hd : Pairwise (fun i j => Disjoint (p i).slab (p j).slab))
    (hi : i ∉ s) (F : SpinConfiguration N → ℝ) (hβ : 0 ≤ β) (σ τ : SpinConfiguration N)
    (η : Pattern N (p i).interior) :
    stage p F hβ (insert i s) (fillRegion (p i).interior σ η) τ =
      Real.exp (F (insertRow (p i) (patch (centersOf p s) σ τ)
        ((p i).row (fillRegion (p i).interior σ η))) - losses p hβ s σ τ) *
        Real.exp (-(p i).loss hβ (fillRegion (p i).interior σ η) τ) := by
  let ξ := fillRegion (p i).interior σ η
  have hl : losses p hβ s ξ τ = losses p hβ s σ τ := by
    refine Finset.sum_congr rfl fun j hj =>
      (p j).loss_congr hβ (fun x hx => ?_) (fun _ _ => rfl)
    exact dite_eq_right (outside_other hd (ne_of_mem_of_not_mem hj hi).symm hx)
  have he : patch (centersOf p (insert i s)) ξ τ =
      insertRow (p i) (patch (centersOf p s) σ τ) ((p i).row ξ) := by
    rw [insertRow_eq, show centersOf p (insert i s) = (p i).center ∪ centersOf p s from
      Finset.biUnion_insert]
    funext x
    by_cases hx : x ∈ (p i).center
    · simp [patch, hx]
    by_cases hs : x ∈ centersOf p s
    · simp [patch, hx, hs, ξ, fillRegion, outside_centers hd hi hs]
    · simp [patch, hx, hs]
  have hs : losses p hβ (insert i s) ξ τ = (p i).loss hβ ξ τ + losses p hβ s σ τ := by
    rw [← hl, losses, Finset.sum_insert hi]
    rfl
  rw [stage, he, hs, ← Real.exp_add, add_comm ((p i).loss hβ ξ τ), ← sub_sub, sub_eq_add_neg]

theorem stage_keep (hd : Pairwise (fun i j => Disjoint (p i).slab (p j).slab))
    (hi : i ∉ s) (F : SpinConfiguration N → ℝ)
    (hF : DependsOn F (centersOf p Finset.univ : Set Site))
    (hβ : 0 ≤ β) (σ τ : SpinConfiguration N) (η : Pattern N (p i).interior) :
    stage p F hβ s σ (fillRegion (p i).interior τ η) =
      Real.exp (F (insertRow (p i) (patch (centersOf p s) σ τ)
        ((p i).row (fillRegion (p i).interior τ η))) - losses p hβ s σ τ) := by
  let ξ := fillRegion (p i).interior τ η
  have hl : losses p hβ s σ ξ = losses p hβ s σ τ := by
    refine Finset.sum_congr rfl fun j hj =>
      (p j).loss_congr hβ (fun _ _ => rfl) (fun x hx => ?_)
    exact dite_eq_right (outside_other hd (ne_of_mem_of_not_mem hj hi).symm hx)
  rw [stage, hl, insertRow_eq]
  refine congrArg Real.exp (congrArg (· - losses p hβ s σ τ) (hF fun x hx => ?_))
  by_cases hc : x ∈ (p i).center
  · have hs : x ∉ centersOf p s :=
      fun h => outside_centers hd hi h ((p i).center_subset hc)
    simp [patch, hs, hc]
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
  have hne : i ≠ j := by rintro rfl; exact hc hj
  have ho := outside_other hd hne ((p j).interior_subset ((p j).center_subset hj))
  simp [patch, hc, fillRegion, ho]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
