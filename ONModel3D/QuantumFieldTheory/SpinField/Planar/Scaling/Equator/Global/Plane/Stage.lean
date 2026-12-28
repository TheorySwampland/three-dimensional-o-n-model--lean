module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Record

/-! Grouping the digits at each site preserves the pinning law,
including the two gain inequalities. There is no bound here on the
number of sites read or the number of digits per angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition

variable {A B : Finset Sweep.Site}

theorem block_inter (k : ℕ) (A B : Finset Sweep.Site) :
    block k (A ∩ B) = block k A ∩ block k B := by
  ext
  simp only [mem_block,Finset.mem_inter]
  tauto

theorem block_union (k : ℕ) (A B : Finset Sweep.Site) :
    block k (A ∪ B) = block k A ∪ block k B := by
  ext
  simp only [mem_block,Finset.mem_union]
  tauto

theorem block_sdiff (k : ℕ) (A B : Finset Sweep.Site) :
    block k (A \ B) = block k A \ block k B := by
  ext
  simp only [mem_block,Finset.mem_sdiff]
  tauto

theorem block_disjoint (k : ℕ) (h : Disjoint A B) :
    Disjoint (block k A) (block k B) :=
  Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp h (mem_block.mp hx).1 (mem_block.mp hy).1

theorem stage_info (μ : ProbabilityMeasure (Bit → Bool)) (U : Finset Sweep.Site)
    (k : ℕ) (Z A B : Finset Sweep.Site) :
    info (stage μ U k) Z A B =
      info (Pinned.profile μ (block k U)) (block k Z) (block k A) (block k B) := by
  simp only [info,cmi,stage,block_empty,block_union]

theorem stage_law (μ : ProbabilityMeasure (Bit → Bool)) (U : Finset Sweep.Site)
    (k : ℕ) : Law U (stage μ U k) := by
  have h := Pinned.law μ (block k U)
  constructor
  · intro Z _
    rw [stage,block_empty,Pinned.profile_empty]
  · intro Z hZ A B hd hu
    refine h.pure _ (block_mono le_rfl hZ) _ _ (block_disjoint k hd) ?_
    rw [← block_union,hu,block_sdiff]
  · intro Z hZ A B
    simpa only [stage,block_inter,block_union] using
      h.submodular _ (block_mono le_rfl hZ) (block k A) (block k B)
  · intro Z E A hZ hE hA
    have he := block_mono (le_refl k) hE
    have ha := block_mono (le_refl k) hA
    rw [block_sdiff] at he
    rw [block_sdiff,block_union] at ha
    rw [stage_info,stage,stage,block_union]
    exact h.gain_le (block_mono le_rfl hZ) he ha
  intro Z E A B hZ hE hA hB
  have he := block_mono (le_refl k) hE
  have hb := block_mono (le_refl k) hB
  rw [block_sdiff] at he
  rw [block_sdiff,block_union] at hb
  simp only [stage,block_union]
  exact h.gain_mono (block_mono le_rfl hZ) he (block_mono le_rfl hA) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane
end
