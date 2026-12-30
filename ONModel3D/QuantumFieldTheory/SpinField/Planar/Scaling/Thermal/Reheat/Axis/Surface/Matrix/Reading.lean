module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Fitted
import Mathlib.Tactic.Ring

/-! With volume and temperature fixed, the mutual information
and every difference of two readings have a common digit limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Patch

open Filter
open UniqueCFT.Entropy
open Equator.Loop.Time.Light (Fitted reading mesh eventually_mesh)
open Equator.Plane (layer block block_union block_mono block_disjoint block_empty data stage_empty)
open scoped Topology

variable (b : ℕ → Length.Band) {A C B : Equator.Loop.Time.Light.Patch}

theorem cost_of_disjoint (i n k : ℕ) (hd : Disjoint (A i n) (B i n)) :
    cost b A B (i,n,k) = Mutual.info (Mutual.finiteJoint (data (sample (b i) n))
      (block k (layer n)) (block_disjoint k hd)) := by
  let f := fun (T : Finset Sweep.Site) (h : Disjoint (A i n) T) =>
    Mutual.info (Mutual.finiteJoint (data (sample (b i) n)) (block k (layer n)) (block_disjoint k h))
  change f (B i n \ A i n) disjoint_sdiff_self_right = f (B i n) hd
  exact (show ∀ T (h : Disjoint (A i n) T), T = B i n → f T h = f (B i n) hd from
    fun _ _ h => by subst h; rfl) _ disjoint_sdiff_self_right (Finset.sdiff_eq_self_of_disjoint hd.symm)

theorem limit (i n : ℕ) (hd : Disjoint (A i n) (C i n))
    (ha : A i n ⊆ layer n) (hc : C i n ⊆ layer n) :
    Tendsto (fun k => cost b A C (i,n,k)) atTop
      (𝓝 (Partition.info (record (b i) n) ∅ (A i n) (C i n))) := by
  refine ((Equator.Plane.converges (sampled (b i) n) (layer n)).info_limit ∅ (A i n) (C i n)).congr ?_
  intro k
  have hi := block_mono (le_refl k) (Finset.union_subset ha hc)
  rw [block_union] at hi
  rw [cost_of_disjoint b i n k hd,← Mutual.cmi_finiteEntropy_eq_info _ _ (block_disjoint k hd) hi]
  rw [Partition.info,cmi,Finset.union_empty,Finset.empty_union,stage_empty _ _ ha,
    stage_empty _ _ hc,stage_empty _ _ (Finset.empty_subset _),stage_empty _ _ (Finset.union_subset ha hc)]
  simp only [cmi,Finset.union_empty,Finset.empty_union,block_empty,block_union]

theorem approx {l : Filter ℕ} {K : ℝ} (h : Fitted l A C B)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᶠ n in atTop,
      reading (record (b i) n ∅) (A i n) (C i n) (B i n) ≤ K+ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in mesh l, cost b A B u - cost b A C u ≤ K+ε := by
  apply eventually_mesh.mpr
  filter_upwards [h,he _ (half_pos hε)] with i hi hi'
  filter_upwards [hi,hi'] with n hn hn'
  obtain ⟨hd,hd',ha,hc,hb⟩ := hn
  have ht := (limit b i n hd' ha hb).sub (limit b i n hd ha hc)
  refine (ht.eventually_lt_const (show _ < K+ε from ?_)).mono fun _ hk => hk.le
  convert hn'.trans_lt (add_lt_add_right (half_lt_self hε) K) using 1
  simp only [reading,Partition.info,cmi,Finset.union_empty,Finset.empty_union]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Patch
end
