module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Assign only stations whose color disagrees with their original tick to its mate. A mixed cell cannot straddle the deleted region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Finset Spherical.Atlas
open Recovery.Layer.Match
open scoped Classical

variable {V X : Finset Site} {n N : ℕ} (hn : 0 < n)

def color (hn : 0 < n) (N : ℕ) (X : Finset Site) (i : Site) :=
  let y := assign hn N i
  if i ∈ X ↔ red y then y else twin y

theorem colored (N : ℕ) (X : Finset Site) (i : Site) :
    red (color hn N X i) ↔ i ∈ X := by
  unfold color
  dsimp only
  split
  next h => exact h.symm
  next h =>
    rw [changes]
    tauto

theorem shifted (N : ℕ) (X : Finset Site) (i : Site) :
    dist (assign hn N i).center (color hn N X i).center ≤ 4*(1/(n:ℝ)) := by
  unfold color
  dsimp only
  split
  · rw [dist_self]
    positivity
  exact nearby hn _

theorem distance_color (N : ℕ) (X : Finset Site) (i : Site) :
    dist (Spherical.Atlas.chart north (Stair.point N i)) (color hn N X i).center ≤ 6*(1/(n:ℝ)) := by
  refine (dist_triangle _ (assign hn N i).center _).trans ?_
  linarith only [assignment hn N i,shifted hn N X i]

theorem excludes (N : ℕ) (X : Finset Site) (i : Site) :
    color hn N X i ∈ X.image (color hn N X) ↔ i ∈ X := by
  refine ⟨?_,mem_image_of_mem _⟩
  intro hi
  obtain ⟨j,hj,he⟩ := mem_image.mp hi
  rw [← colored hn N X i,← he,colored]
  exact hj

theorem count_color (X : Finset Site) {K : ℕ}
    (h : ∀ y, (V.filter fun i => assign hn N i = y).card ≤ K)
    (y : Cell n) :
    (V.filter fun i => color hn N X i = y).card ≤ 2*K := by
  have hh : (V.filter fun i => color hn N X i = y) ⊆
      (V.filter fun i => assign hn N i = y) ∪ (V.filter fun i => assign hn N i = twin y) := by
    intro i hi
    obtain ⟨hv,he⟩ := mem_filter.mp hi
    rw [mem_union,mem_filter,mem_filter,← he,color]
    dsimp only
    split
    · exact .inl ⟨hv,rfl⟩
    exact .inr ⟨hv,(twice _).symm⟩
  rw [two_mul K]
  exact (card_le_card hh).trans ((card_union_le ..).trans (Nat.add_le_add (h y) (h (twin y))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
