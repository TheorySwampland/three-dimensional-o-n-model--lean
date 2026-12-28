module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Cut

/-! A single-color subtable of the superposition is exactly the usual
net table, indexed by label offsets from the old root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Nets

def localTag (i : Label) : Site ↪ Label :=
  (Equiv.addLeft i.2).toEmbedding.trans (tag i.1)

variable (N : Nets)

theorem relative_center (ω : Sample) (i : Label) (j : Site) :
    N.point ω (localTag i j) - embed (N.anchor ω i) =
      Grid.Net.center N.k (N.length i.1) (N.point ω i - embed (N.anchor ω i)) ω.1 j :=
  Frame.position_eq_center N.k_pos (N.length_pos i.1) ω.1 (side ω i.1).1.1 i.2 j rfl

theorem point_localTag (ω : Sample) (i : Label) (j : Site) :
    N.point ω (localTag i j) - N.point ω i =
      N.length i.1 • Grid.turn ω.1 (Grid.Net.relative N.k j) := by
  have ht := N.relative_center ω i j
  have hm : N.point ω i - embed (N.anchor ω i) ∈ cell := phase_mem _
  rw [Grid.Net.center,offset, Set.indicator_of_mem hm,id_eq] at ht
  rw [← sub_sub_sub_cancel_right _ _ (embed (N.anchor ω i)),ht,add_sub_cancel_left]

theorem localTag_mem (ω : Sample) (i : Label) (j : Site) :
    localTag i j ∈ N.cut ω i ↔ j ∈ Grid.Net.cells N.k (N.depth i.1) := by
  rw [mem_cut,point_localTag,Geometry.radius_smul (N.length_pos i.1).le,
    Grid.Net.radial (by linarith [N.hk] : 1 ≤ (N.k : ℝ)) (N.depth_one i.1) j ω.1]
  rw [depth,← mul_div_assoc,le_div_iff₀' (N.length_pos i.1)]

def pure (ω : Sample) (i : Label) : Finset Label :=
  (N.cut ω i).filter fun j => j.1 = i.1

theorem pure_self (ω : Sample) (i : Label) : i ∈ N.pure ω i :=
  Finset.mem_filter.mpr ⟨N.cut_self ω i,rfl⟩

theorem pure_eq (ω : Sample) (i : Label) :
    N.pure ω i = (Grid.Net.cells N.k (N.depth i.1)).map (localTag i) := by
  ext j
  rw [pure, Finset.mem_filter,Finset.mem_map]
  constructor
  · rintro ⟨hj,he⟩
    have heq : localTag i (j.2 - i.2) = j :=
      Prod.ext he.symm (show i.2 + (j.2 - i.2) = j.2 by abel)
    refine ⟨_,(N.localTag_mem ω i _).mp ?_,heq⟩
    rwa [heq]
  · rintro ⟨k,hk,rfl⟩
    exact ⟨(N.localTag_mem ω i _).mpr hk,rfl⟩

def pureEquiv (ω : Sample) (i : Label) :
    Grid.Net.Index N.k (N.depth i.1) ≃ ↥(N.pure ω i) :=
  (Finset.equivMap (localTag i) (Grid.Net.cells N.k (N.depth i.1))).trans
    (Equiv.subtypeEquivRight fun _ => by rw [N.pure_eq])

theorem pureEquiv_val (ω : Sample) (i : Label) (j : Grid.Net.Index N.k (N.depth i.1)) :
    (N.pureEquiv ω i j).val = localTag i j.val := rfl

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
