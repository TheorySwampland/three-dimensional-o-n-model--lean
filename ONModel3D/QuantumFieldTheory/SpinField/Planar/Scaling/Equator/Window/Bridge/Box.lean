module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Split

/-! Pin the complement of two well-separated cubes. Every active
nearest-neighbor edge of the actual free graph now has its two
unpinned endpoints on the same side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites)
variable {Λ S X Y : Finset Site} {x y : Site} {m n : ℕ}

@[expose] def outside (Λ X Y : Finset Site) : Finset ↥Λ :=
  univ.filter fun z => z.val ∉ X ∧ z.val ∉ Y

theorem outside_subset (hX : Disjoint S X) (hY : Disjoint S Y) :
    observedSites Λ S ⊆ outside Λ X Y := by
  intro z hz
  have h := (mem_observedSites Λ S z).mp hz
  exact mem_filter.mpr ⟨mem_univ _,disjoint_left.mp hX h,disjoint_left.mp hY h⟩

theorem apart (h : (m:ℝ) + 1 + n < dist x y)
    {u v : Site} (hu : u ∈ move x (box m)) (hv : v ∈ move y (box n)) :
    1 < dist u v := by
  have hl := in_cube.mp hu
  have hr := in_cube.mp hv
  rw [dist_comm u x] at hl
  linarith only [dist_triangle x u y,dist_triangle u v y,h,hl,hr]

private theorem edge_near (e : LatticeBond) : dist e.1 (target e) ≤ 1 := by
  rw [dist_pi_le_iff zero_le_one]
  intro i
  simp only [target,Pi.add_apply,Pi.single_apply,Int.dist_eq]
  split <;> simp

theorem split_cubes {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site)
    (h : ∀ u ∈ X, ∀ v ∈ Y, 1 < dist u v) :
    Split (freeGraph hβ Λ) (outside Λ X Y) (observedSites Λ X) := by
  have hleft {x : ↥Λ} (hx : x.val ∉ Y) :
      x ∈ outside Λ X Y ∨ x ∈ observedSites Λ X := by
    by_cases hX : x.val ∈ X
    · exact Or.inr ((mem_observedSites Λ X x).mpr hX)
    exact Or.inl (mem_filter.mpr ⟨mem_univ _,hX,hx⟩)
  intro e
  let a := (freeGraph hβ Λ).left e
  let b := (freeGraph hβ Λ).right e
  have he : dist a.val b.val ≤ 1 := edge_near e.val
  right
  by_cases ha : a.val ∈ Y
  · right
    refine ⟨Or.inr ?_,Or.inr ?_⟩
    · intro hx
      have hh := h a.val ((mem_observedSites Λ X a).mp hx) a.val ha
      exact hh.not_ge (by rw [dist_self]; exact zero_le_one)
    · intro hx
      have hh := h b.val ((mem_observedSites Λ X b).mp hx) a.val ha
      rw [dist_comm] at hh
      exact hh.not_ge he
  by_cases hb : b.val ∈ Y
  · right
    refine ⟨Or.inr ?_,Or.inr ?_⟩
    · intro hx
      exact (h a.val ((mem_observedSites Λ X a).mp hx) b.val hb).not_ge he
    · intro hx
      have hh := h b.val ((mem_observedSites Λ X b).mp hx) b.val hb
      exact hh.not_ge (by rw [dist_self]; exact zero_le_one)
  exact Or.inl ⟨hleft ha,hleft hb⟩

theorem center_mem (x : Site) (m : ℕ) : x ∈ move x (box m) :=
  in_cube.mpr (by rw [dist_self]; positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
