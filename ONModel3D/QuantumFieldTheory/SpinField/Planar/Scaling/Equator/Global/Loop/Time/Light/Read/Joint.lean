module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Read.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage
public import UniqueCFT.Entropy.Mutual.Plane
import Mathlib.Tactic.Ring

/-! # The receiver comparison as a difference of joint information -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

open Plane (block block_disjoint layer sample data stage)

theorem reading_eq (n k : ℕ) {A C B : Finset Sweep.Site}
    (hd : Disjoint A C) (hd' : Disjoint A B)
    (ha : A ⊆ layer n) (hc : C ⊆ layer n) (hb : B ⊆ layer n) :
    reading (stage (data (sample n)) (layer n) k ∅) A C B =
      Mutual.info (Mutual.finiteJoint (data (sample n)) (block k (layer n))
        (block_disjoint k hd')) -
      Mutual.info (Mutual.finiteJoint (data (sample n)) (block k (layer n))
        (block_disjoint k hd)) := by
  have hi := Plane.block_mono (le_refl k) (Finset.union_subset ha hb)
  have hj := Plane.block_mono (le_refl k) (Finset.union_subset ha hc)
  rw [Plane.block_union] at hi hj
  rw [← Mutual.cmi_finiteEntropy_eq_info _ _ (block_disjoint k hd') hi,← Mutual.cmi_finiteEntropy_eq_info _ _ (block_disjoint k hd) hj]
  rw [reading,Plane.stage_empty _ _ (Finset.union_subset ha hc),Plane.stage_empty _ _ hc,
    Plane.stage_empty _ _ (Finset.union_subset ha hb),Plane.stage_empty _ _ hb]
  simp only [cmi,Finset.union_empty,Finset.empty_union,Plane.block_union]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
