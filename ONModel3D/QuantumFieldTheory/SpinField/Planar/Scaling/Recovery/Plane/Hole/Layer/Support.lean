module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Forecast.Support

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer

open Filter Finset UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane (block mem_block block_union)

variable {ι : Type} [DecidableEq ι] (Y Z : ι → Region)
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hv : (V : Filter Index) ≤ mesh U) (hd : ∀ᶠ i in U, separated Y Z i)

omit [DecidableEq ι] in
theorem cut_union_Z {p : Index} (h : fits Y Z p) (S : Finset ι) :
    S.biUnion (cut Y Z p).Z = block p.2.2 (holes Z S p.1) := by
  ext b
  simp only [mem_biUnion,cut_Z h,mem_block,holes]
  constructor
  · rintro ⟨j,hj,hb,hk⟩
    exact ⟨⟨j,hj,hb⟩,hk⟩
  · rintro ⟨⟨j,hj,hb⟩,hk⟩
    exact ⟨j,hj,hb,hk⟩

include hv hd in
theorem joint_on [Finite ι] (S : Finset ι) :
    Wave.On V (patch (holes Y S) (holes Z S)) (joint Y Z S) := by
  filter_upwards [(eventually_fits Y Z hd).filter_mono hv] with p hp
  let A := patch (holes Y S) (holes Z S)
  have he : A.bits p = S.biUnion (cut Y Z p).Y ∪ S.biUnion (cut Y Z p).Z := by
    rw [cut_union hp,cut_union_Z Y Z hp,← block_union]
    rfl
  change ∃ hs : A.bits p ⊆ Patch.total p,
    ∃ x : Matrix (UniqueCFT.Entropy.Pattern (A.bits p)) (UniqueCFT.Entropy.Pattern (A.bits p)) ℂ,
      (joint Y Z S).val p = Wave.onRegion hs x
  rw [he]
  exact (cut Y Z p).supported (law p) S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer
end
