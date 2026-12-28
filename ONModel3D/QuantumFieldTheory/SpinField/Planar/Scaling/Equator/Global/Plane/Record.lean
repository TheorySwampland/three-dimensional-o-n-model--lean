module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Definition
public import UniqueCFT.Entropy.Pinned.Profile

/-! The finite box record and the reading on the infinite plane.
At each bit depth the record is averaged with its actual branch weights.
The bit limit is taken inside each fixed spatial volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy
open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

def stage (μ : ProbabilityMeasure (Bit → Bool)) (U : Finset Sweep.Site)
    (k : ℕ) (Z A : Finset Sweep.Site) :=
  Pinned.profile μ (block k U) (block k Z) (block k A)

def profile (μ : ProbabilityMeasure (Bit → Bool)) (U Z A : Finset Sweep.Site) :=
  limUnder atTop (fun k => stage μ U k Z A)

def record (n : ℕ) := profile (data (sample n)) (layer n)

def entropy (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Sweep.Site) :=
  limUnder atTop (fun k => regionEntropy (data ν) (block k A))

@[simp] theorem block_empty (k : ℕ) : block k ∅ = ∅ := by simp [block]

@[simp] theorem mem_block {k : ℕ} {i : Bit} {A : Finset Sweep.Site} :
    i ∈ block k A ↔ i.1 ∈ A ∧ i.2 < k := by simp [block]

theorem block_mono {k j : ℕ} {A B : Finset Sweep.Site} (hk : k ≤ j) (ha : A ⊆ B) :
    block k A ⊆ block j B := by
  intro i hi
  obtain ⟨hx,ht⟩ := mem_block.mp hi
  exact mem_block.mpr ⟨ha hx,ht.trans_le hk⟩

theorem stage_empty (μ : ProbabilityMeasure (Bit → Bool)) {U A : Finset Sweep.Site}
    (k : ℕ) (ha : A ⊆ U) :
    stage μ U k ∅ A = finiteEntropy μ (block k U) (block k A) := by
  rw [stage,block_empty,Pinned.profile_unpinned μ (block_mono le_rfl ha)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane
end
