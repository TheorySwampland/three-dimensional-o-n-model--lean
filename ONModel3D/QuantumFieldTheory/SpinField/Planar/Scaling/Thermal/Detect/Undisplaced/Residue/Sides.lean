module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Dual.Sides
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! The two sides of the block are separated at the price of the defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse

section

variable {β : ℝ}

open MeasureTheory InformationTheory ProbabilityTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Critical NonGaussian Scaling.Equator.Window.Ramp
open scoped ENNReal Classical

open UniqueCFT.Entropy

theorem trueInfo_cube (X : ℝ) {y : Site} {B : ℕ}
    {S U V : Finset Site} {Y : Panel} (hB : 0 < B)
    (hS : S ⊆ move y (box (7 * B))) (hU : U ⊆ move y (box (7 * B)))
    (hV : V ⊆ move y (box (7 * B))) (hY : Y.support ⊆ move y (box (7 * B)))
    (huv : Disjoint U V) :
    trueInfo (Block.law β y (5 * B)) S U V (Register.signal Y X) = ENNReal.ofReal
      (cmi (White.H (Block.law β y (5 * B)) X) (truth U) (truth S ∪ Y.read) (truth V)) := by
  have h : neighborhood (move y (box (7 * B))) ⊆ move y (box (4 * (5 * B))) :=
    (PhaseDiagram.XY.Current.Packing.neighborhood_move_subset y _).trans
      (Finset.map_subset_map.mpr
        ((Activation.neighborhood_box _).trans (Cut.box_subset (by omega))))
  have hm : ResamplesWindow β (move y (box (7 * B))) (Block.law β y (5 * B)) :=
    fun F => integral_resample_of_interior β h 0 (exterior 0) (StatisticalMechanics.observe F)
  exact Register.trueInfo_exact X hm hS hU hV hY huv

theorem trueInfo_bound (X : ℝ) {y : Site} {B : ℕ}
    {S U V : Finset Site} {Y : Panel} (hB : 0 < B)
    (hS : S ⊆ move y (box (7 * B))) (hU : U ⊆ move y (box (7 * B)))
    (hV : V ⊆ move y (box (7 * B))) (hY : Y.support ⊆ move y (box (7 * B)))
    (huv : Disjoint U V) :
    trueInfo (Block.law β y (5 * B)) S U V (Register.signal Y X) ≤ ENNReal.ofReal
      (cmi (White.H (Block.law β y (5 * B)) X) (truth U) (truth S ∪ Y.read) (truth V)) :=
  (trueInfo_cube X hB hS hU hV hY huv).le

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block

section

variable {β : ℝ}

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
    Disjoint (Block.ring c L v) (centralBox c L v) := by
  have h : centralBox c L v ⊆ ball c L v 3 :=
    Finset.map_subset_map.mpr (Cut.box_subset (by omega))
  exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (h hy)

variable {J : Finset Site} {x : Profile}

include h in
theorem Panel.innerInfo_bound (hν : Row β ν) (hJ : J ∈ pinsets v)
    (hx : ∀ i ∈ A, 0 < N.varying ω b x (j i)) :
    trueInfo (law β (center c L v) (5 * width L)) (region c L J) (tile c L v) (distantBox c L v)
      (Cell.white N ν r ω b j (innerRows N ω c L v j A) x) ≤
      innerInfo β N ν r ω b j A c L v J x := by
  have ht : innerRows N ω c L v j A ⊆ A := fun _ hi => (mem_innerRows.mp hi).1
  have hi : tile c L v ⊆ move (center c L v) (box (7 * width L)) :=
    Finset.map_subset_map.mpr (Cut.box_subset (by unfold width; omega))
  refine (Pulse.Cell.info_merge (N := N) (j := j) (b := b) (ω := ω) (x := x)
    (A := innerRows N ω c L v j A) hν
    (hν.boxSum_pos (width L)) (fun i hi => hx i (ht hi)) r
    (law β (center c L v) (5 * width L)) (region c L J) (tile c L v) (distantBox c L v)).trans ?_
  exact Pulse.trueInfo_bound (y := center c L v) (B := width L)
    (Y := whitePanel N ν r ω b j (innerRows N ω c L v j A) (boxSum ν (width L)) x)
    (boxSum ν (width L))
    (width_pos L) (pins_inside (c := c) (L := L) hJ) hi
    Finset.sdiff_subset (h.white_inside ν ht (boxSum ν (width L)) x) (tile_distant c L v)

include h in
theorem Panel.outerInfo_bound (hν : Row β ν) (hJ : J ∈ pinsets v)
    (hx : ∀ i ∈ A, 0 < N.varying ω b x (j i)) :
    trueInfo (law β (center c L v) (5 * width L)) (region c L J) (Block.ring c L v) (centralBox c L v)
      (Cell.white N ν r ω b j (outerRows N ω c L v j A) x) ≤
      outerInfo β N ν r ω b j A c L v J x := by
  have ht : outerRows N ω c L v j A ⊆ A := fun _ hi => (mem_outerRows.mp hi).1
  have hi : centralBox c L v ⊆ move (center c L v) (box (7 * width L)) :=
    Finset.map_subset_map.mpr (Cut.box_subset (by omega))
  have hp : Block.ring c L v ⊆ move (center c L v) (box (7 * width L)) :=
    Finset.sdiff_subset.trans (four_in_seven c L v)
  refine (Pulse.Cell.info_merge (N := N) (j := j) (b := b) (ω := ω) (x := x)
    (A := outerRows N ω c L v j A) hν
    (hν.boxSum_pos (width L)) (fun i hi => hx i (ht hi)) r
    (law β (center c L v) (5 * width L)) (region c L J) (Block.ring c L v) (centralBox c L v)).trans ?_
  exact Pulse.trueInfo_bound (y := center c L v) (B := width L)
    (Y := whitePanel N ν r ω b j (outerRows N ω c L v j A) (boxSum ν (width L)) x)
    (boxSum ν (width L))
    (width_pos L) (pins_inside (c := c) (L := L) hJ) hp
    hi (h.white_inside ν ht (boxSum ν (width L)) x) (ring_central c L v)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

variable (c : Site) (L : ℕ) {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u))
    (v : Site) (J : Finset Site)

variable (β) in
def ring : Kernel (Pulse.Record c L J I × Rim c L v) (Core c L v) :=
  (Block.ringLaw β c L S hS v J).comap
    (fun z => repackage S (restoreRim c L v J z) z.1.2)
    (measurable_repackage S hS (measurable_restoreRim c L v J)
      (measurable_snd.comp measurable_fst))

instance ring_markov : IsMarkovKernel (ring β c L S hS v J) := by
  unfold ring
  infer_instance

variable (β) in
def base : Kernel (Pulse.Record c L J I) (Core c L v) :=
  (Block.freeLaw β c L S hS v J).comap
    (fun z => repackage S (Pulse.restore c L J z) z.2)
    (measurable_repackage S hS (measurable_restore c L J) measurable_snd)

instance base_markov : IsMarkovKernel (base β c L S hS v J) := by
  unfold base
  infer_instance

theorem ring_apply (z : Pulse.Record c L J I × Rim c L v) :
    ring β c L S hS v J z =
      (Block.pinned β c L S hS z.1.2 v J (restoreRim c L v J z)).toMeasure.map
        (LayerBridge.Exterior.read (Block.tile c L v)) := by
  change (Block.pinned β c L S hS (output S (repackage S (restoreRim c L v J z) z.1.2))
    v J (restoreRim c L v J z)).toMeasure.map _ = _
  rw [output_repackage]

theorem base_apply (z : Pulse.Record c L J I) :
    base β c L S hS v J z =
      (Heat.post (Block.baseline β c L v J z.1) (table S) 1 z.2).map
        (LayerBridge.Exterior.read (Block.tile c L v)) := by
  change (Block.reference β c L S hS (output S (repackage S (Pulse.restore c L J z) z.2))
    v J (Pulse.restore c L J z)).toMeasure.map _ = _
  have e : LayerBridge.Exterior.read (Block.region c L J) (Pulse.restore c L J z) = z.1 := by
    funext i
    simp only [LayerBridge.Exterior.read,Pulse.restore,fillRegion,dite_eq_left i.property]
  simp only [output_repackage,Block.reference,Block.referencePrior,e]
  rfl

theorem comap_ring (hlocal : ∀ u, Block.Local L (S u)) (hj : J ∈ Block.pinsets v) :
    (ring β c L S hS v J).comap (known c L S v J) (measurable_known c L S hS v J) =
      Block.ringLaw β c L S hS v J := by
  apply Kernel.ext
  intro p
  rw [Kernel.comap_apply, ring_apply]
  refine Block.pinned_depends (c := c) S hS (output S p) hlocal hj ?_
  intro x hx
  by_cases h : x ∈ Block.ring c L v
  · simp only [known, restoreRim, fillRegion, dite_eq_left h, LayerBridge.Exterior.read]
  have hm := (Finset.mem_union.mp hx).resolve_right h
  simp only [known,restoreRim,fillRegion,dite_eq_right h,Pulse.restore,dite_eq_left hm,LayerBridge.Exterior.read]

theorem comap_base :
    ((base β c L S hS v J).comap Prod.fst measurable_fst).comap
      (known c L S v J) (measurable_known c L S hS v J) =
      Block.freeLaw β c L S hS v J := by
  apply Kernel.ext
  intro p
  rw [Kernel.comap_apply,Kernel.comap_apply,base_apply]
  rfl

variable (β) in
def law : Measure ((Pulse.Record c L J I × Rim c L v) × Core c L v) :=
  (Block.dataLaw β c L v I).map (known c L S v J) ⊗ₘ ring β c L S hS v J

theorem compressed (hlocal : ∀ u, Block.Local L (S u)) (hj : J ∈ Block.pinsets v) :
    Block.information β c L S hS v J =
      PhaseDiagram.XY.Current.localKL (law β c L S hS v J) ((base β c L S hS v J).comap Prod.fst measurable_fst) := by
  rw [Block.information,← comap_ring c L S hS v J hlocal hj,← comap_base,
    pullback,PhaseDiagram.XY.Current.localKL,law,Measure.fst_compProd]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse
end
