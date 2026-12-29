module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Bit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Region

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator.Plane (Bit block mem_block)
open Scaling.Equator.Plane.Bridge (Row)
open Scaling.Equator.Loop.Time.Light
open NonGaussian (betaChi)
open scoped Matrix.Norms.L2Operator

/-- Site translation of a finite block relabels its bits at the same depth. -/
theorem block_map (d : Sweep.Site) (n : ℕ) (B : Finset Sweep.Site) :
    block n (B.map (Equiv.addLeft d).toEmbedding) = (block n B).map (slide d).toEmbedding := by
  ext i
  rw [mem_block,Finset.mem_map,Finset.mem_map]
  constructor
  · rintro ⟨⟨j,hj,h⟩,hi⟩
    change d + j = i.1 at h
    exact ⟨(j,i.2),mem_block.mpr ⟨hj,hi⟩,Prod.ext h rfl⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨⟨j.1,(mem_block.mp hj).1,rfl⟩,(mem_block.mp hj).2⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

private theorem fixed_of_eq {B : Finset Sweep.Site} {n : ℕ} {s : Finset Bit}
    (h : block n B = s) (M : Matrix (Row s) (Row s) ℂ) {K : ℝ} (hm : ‖M‖ ≤ K) :
    Edge.Fixed hν B K (Edge.digit hν s M) := by
  subst s
  exact ⟨n,M,hm,rfl⟩

/-- The translated digit operator is fixed on the translated spatial
block with the original matrix norm bound. -/
theorem shifted_block (d : Sweep.Site) {n : ℕ} {B : Finset Sweep.Site}
    (M : Matrix (Row (block n B)) (Row (block n B)) ℂ) {K : ℝ} (hm : ‖M‖ ≤ K) :
    Edge.Fixed hν (B.map (Equiv.addLeft d).toEmbedding) K
      (Edge.digit hν ((block n B).map (slide d).toEmbedding)
        (Matrix.reindex (relabel (slide d) (block n B)) (relabel (slide d) (block n B)) M)) := by
  refine fixed_of_eq hν (block_map d n B) _ ?_
  rwa [Scaling.Equator.Contact.Outer.Multiply.norm_reindex]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
