module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! # Rectangles for true pinned blocks

The center tile is omitted from the pinned set. The other potential
locations form a cube of seven blocks in each coordinate, so the
same numerical upper bound covers all choices of pins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

open Displacement.Report
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)

def tileEnds (c : Site) (L : ℕ) (v : Site) : Site × Site :=
  (fun i => center c L v i - (L : ℤ),fun i => center c L v i + (L : ℤ))

theorem tile_rect (c : Site) (L : ℕ) (v : Site) :
    tile c L v = Layer.rect (tileEnds c L v) := by
  ext x
  have h := mem_move (Λ := box L) (center c L v) (x - center c L v)
  rw [show center c L v + (x - center c L v) = x by abel] at h
  rw [tile,h,box_mem_iff]
  simp only [Layer.rect,tileEnds,Fintype.mem_piFinset,Finset.mem_Icc,Pi.sub_apply]
  exact forall_congr' fun i => by omega

theorem pinsets_rect (c : Site) (L : ℕ) {v : Site} {J : Finset Site} (hJ : J ∈ pinsets v) :
    ∃ K : Finset (Site × Site), K.card ≤ 343 ∧ region c L J = K.biUnion Layer.rect := by
  refine ⟨J.image (tileEnds c L),Finset.card_image_le.trans ?_,?_⟩
  · refine (Finset.card_le_card (mem_pinsets.mp hJ).1).trans ?_
    rw [move,Finset.card_map,box_card]
    norm_num
  rw [region,Finset.image_biUnion]
  exact Finset.biUnion_congr rfl fun i _ => tile_rect c L i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
