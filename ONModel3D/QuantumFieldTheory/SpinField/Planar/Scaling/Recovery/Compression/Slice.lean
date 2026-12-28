module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Compression.Grid

/-! Projecting a selected coordinate reads only blocks supported on
that side of the partition. In each such block one spin component
suffices. The selection may be empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Compression

open Stress.Fixed.Construction.Displacement.Report
open Matrix
open White (Index)
open Gaussian (Table)
variable {r m : ℕ} {H : ℝ} {I : Type} [Fintype I]
    {e : (I × Fin 2) ↪ Index r}

namespace Grid

variable (G : Grid r m (Set.range e) H)

def slice (v : Table (Index r)) (j : Fin m) :=
  ∑ x, G.blocks.matrix (e (x,G.color j)) j * v (e (x,G.color j))

theorem active (hc : ∀ x, (e x).2 = x.2) (v : Table (Index r)) (i : I × Fin 2) :
    G.slice v (G.blocks.tag (e i)) =
      (G.blocks.matrixᵀ *ᵥ v) (G.blocks.tag (e i)) := by
  let j := G.blocks.tag (e i)
  let f := fun x => e (x,G.color j)
  have hf : Function.Injective f := fun _ _ h => (Prod.mk.inj (e.injective h)).1
  refine Fintype.sum_of_injective f hf _ _ ?_ (fun _ => rfl)
  intro k hk
  have hne : G.blocks.tag k ≠ j := by
    intro h
    obtain ⟨x,rfl⟩ := G.separate _ k h.symm (Set.mem_range_self i)
    apply hk
    refine ⟨x.1,congrArg e (Prod.ext rfl ?_)⟩
    exact (congrArg G.color h.symm).trans ((G.colored _).trans (hc x))
  change G.blocks.matrix k j * v k = 0
  simp [Block.Partition.matrix,hne]

theorem projected (hc : ∀ x, (e x).2 = x.2) (v : Table (Index r)) (i : I × Fin 2) :
    (G.blocks.frame.map *ᵥ G.slice v) (e i) = (G.blocks.frame.proj *ᵥ v) (e i) := by
  rw [Gaussian.Frame.proj,← mulVec_mulVec]
  simp only [mulVec,dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : G.blocks.tag (e i) = j
  · subst j
    rw [G.active hc]
    rfl
  simp [Block.Partition.frame,Block.Partition.matrix,hj]

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Compression
end
