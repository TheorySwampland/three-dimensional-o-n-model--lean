module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Quantum.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Patch

/-! The unit section of finite field vectors. At fixed mesh and
volume the mutual information of two patches converges to the entry
of the corresponding full angle table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Quantum

open Filter StatisticalMechanics UniqueCFT.Entropy
open Equator.Loop.Time.Light
open Equator.Plane (data block layer block_disjoint block_mono block_union block_empty stage_empty)
open Turn (ensemble tilted)
open scoped Topology

def state (f : ℕ → ∀ n : ℕ, ↥(box n) → ℝ) : Ultra.sections Wave.Layer :=
  ⟨fun p => Wave.full (data (ensemble (tilted (f p.1 p.2.1)))) (Patch.total p),
    1, fun _ => (Wave.norm_full _ _).le⟩

theorem state_apply (f : ℕ → ∀ n : ℕ, ↥(box n) → ℝ) (p : Index) :
    (state f).val p = Wave.full (data (ensemble (tilted (f p.1 p.2.1)))) (Patch.total p) :=
  rfl

theorem state_norm (f : ℕ → ∀ n : ℕ, ↥(box n) → ℝ) (p : Index) :
    ‖(state f).val p‖ = 1 := Wave.norm_full _ _

theorem norm_state (f : ℕ → ∀ n : ℕ, ↥(box n) → ℝ) (V : Ultrafilter Index) :
    ‖Ultra.vector V (state f)‖ = 1 :=
  tendsto_nhds_unique (Ultra.norm_vector V (state f))
    (tendsto_const_nhds.congr fun p => (state_norm f p).symm)

theorem joint_limit {A B : Finset Sweep.Site} {n : ℕ} (f : ↥(box n) → ℝ)
    (hd : Disjoint A B) (ha : A ⊆ layer n) (hb : B ⊆ layer n) :
    Tendsto (fun k => Mutual.info (Mutual.finiteJoint (data (ensemble (tilted f)))
      (block k (layer n)) (block_disjoint k hd))) atTop (𝓝 (Partition.info (record f) ∅ A B)) := by
  refine ((converges f (layer n)).info_limit ∅ A B).congr ?_
  intro k
  have hi := block_mono (le_refl k) (Finset.union_subset ha hb)
  rw [block_union] at hi
  rw [← Mutual.cmi_finiteEntropy_eq_info _ _ (block_disjoint k hd) hi]
  rw [Partition.info,cmi,Finset.union_empty,Finset.empty_union,
    stage_empty _ _ ha,stage_empty _ _ hb,stage_empty _ _ (Finset.empty_subset _),
    stage_empty _ _ (Finset.union_subset ha hb)]
  simp only [cmi,Finset.union_empty,Finset.empty_union,block_empty,block_union]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Quantum
end
