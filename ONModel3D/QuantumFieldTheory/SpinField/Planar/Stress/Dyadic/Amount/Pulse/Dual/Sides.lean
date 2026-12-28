module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Residual

/-!
# Information in the inner and outer white panels

The selected panels live in the seven-width cube because each owner
touches the central neighborhood. No separation between a true pin
and a tested window is needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory InformationTheory ProbabilityTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Critical NonGaussian
open scoped ENNReal Classical


open Height.Distance Pulse

variable {I : Type} {N : Nets} {ν : Grid.Law} {r : ℕ} {ω : Nets.Sample}
    {b : Bool} {j : I → Nets.Label} {A : Finset I} {c v : Site} {L : ℕ}
    (h : Panel N r ω b j A c L v)

private theorem four_in_seven (c : Site) (L : ℕ) (v : Site) :
    ball c L v 4 ⊆ move (center c L v) (box (7 * width L)) :=
  Finset.map_subset_map.mpr (Cut.box_subset (by unfold width; omega))

include h in
theorem Panel.white_inside (ν : Grid.Law) {T : Finset I} (ht : T ⊆ A) (X : ℝ) (x : Profile) :
    (whitePanel N ν r ω b j T X x).support ⊆ move (center c L v) (box (7 * width L)) := by
  intro z hz
  obtain ⟨hz,⟨i,hi⟩⟩ := mem_white.mp hz
  exact four_in_seven c L v (h.enclosed (ht (mem_owners.mp hi).1) (owner_mem hi hz))

private theorem pins_inside {J : Finset Site} (hJ : J ∈ pinsets v) :
    region c L J ⊆ move (center c L v) (box (7 * width L)) :=
  (Finset.subset_union_left.trans (observed_subset c L hJ)).trans (four_in_seven ..)

private theorem tile_distant (c : Site) (L : ℕ) (v : Site) :
    Disjoint (tile c L v) (distantBox c L v) := by
  have hl : L ≤ ⌊(8:ℝ) / 5 * width L⌋₊ := by
    apply Nat.le_floor
    simp only [width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hh : tile c L v ⊆ move (center c L v) (box ⌊(8:ℝ) / 5 * width L⌋₊) :=
    Finset.map_subset_map.mpr (Cut.box_subset hl)
  exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 (hh hx)

private theorem ring_central (c : Site) (L : ℕ) (v : Site) :
    Disjoint (ring c L v) (centralBox c L v) := by
  have h : centralBox c L v ⊆ ball c L v 3 :=
    Finset.map_subset_map.mpr (Cut.box_subset (by omega))
  exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (h hy)

variable {J : Finset Site} {x : Profile}

include h in
theorem Panel.innerInfo_bound (hν : IsFreeBoundaryState betaChi ν) (hJ : J ∈ pinsets v)
    (hx : ∀ i ∈ A, 0 < N.varying ω b x (j i)) :
    trueInfo (law (center c L v) (5 * width L)) (region c L J) (tile c L v) (distantBox c L v)
      (Cell.white N ν r ω b j (innerRows N ω c L v j A) x) ≤
      innerInfo N ν r ω b j A c L v J x := by
  have ht : innerRows N ω c L v j A ⊆ A := fun _ hi => (mem_innerRows.mp hi).1
  have hi : tile c L v ⊆ move (center c L v) (box (7 * width L)) :=
    Finset.map_subset_map.mpr (Cut.box_subset (by unfold width; omega))
  refine (Cell.info_merge (N := N) (j := j) (b := b) (ω := ω) (x := x)
    (A := innerRows N ω c L v j A) hν
    (Threshold.boxSum_pos hν (width L)) (fun i hi => hx i (ht hi)) r
    (law (center c L v) (5 * width L)) (region c L J) (tile c L v) (distantBox c L v)).trans ?_
  exact trueInfo_bound (y := center c L v) (B := width L)
    (Y := whitePanel N ν r ω b j (innerRows N ω c L v j A) (boxSum ν (width L)) x)
    (boxSum ν (width L))
    (width_pos L) (pins_inside (c := c) (L := L) hJ) hi
    Finset.sdiff_subset (h.white_inside ν ht (boxSum ν (width L)) x) (tile_distant c L v)

include h in
theorem Panel.outerInfo_bound (hν : IsFreeBoundaryState betaChi ν) (hJ : J ∈ pinsets v)
    (hx : ∀ i ∈ A, 0 < N.varying ω b x (j i)) :
    trueInfo (law (center c L v) (5 * width L)) (region c L J) (ring c L v) (centralBox c L v)
      (Cell.white N ν r ω b j (outerRows N ω c L v j A) x) ≤
      outerInfo N ν r ω b j A c L v J x := by
  have ht : outerRows N ω c L v j A ⊆ A := fun _ hi => (mem_outerRows.mp hi).1
  have hi : centralBox c L v ⊆ move (center c L v) (box (7 * width L)) :=
    Finset.map_subset_map.mpr (Cut.box_subset (by omega))
  have hp : ring c L v ⊆ move (center c L v) (box (7 * width L)) :=
    Finset.sdiff_subset.trans (four_in_seven c L v)
  refine (Cell.info_merge (N := N) (j := j) (b := b) (ω := ω) (x := x)
    (A := outerRows N ω c L v j A) hν
    (Threshold.boxSum_pos hν (width L)) (fun i hi => hx i (ht hi)) r
    (law (center c L v) (5 * width L)) (region c L J) (ring c L v) (centralBox c L v)).trans ?_
  exact trueInfo_bound (y := center c L v) (B := width L)
    (Y := whitePanel N ν r ω b j (outerRows N ω c L v j A) (boxSum ν (width L)) x)
    (boxSum ν (width L))
    (width_pos L) (pins_inside (c := c) (L := L) hJ) hp
    hi (h.white_inside ν ht (boxSum ν (width L)) x) (ring_central c L v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
