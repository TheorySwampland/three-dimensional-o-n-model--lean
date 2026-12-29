module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Law
import Mathlib.Tactic.Linarith

/-! The full angular record exists for every finite layer and every tested set, including records extending outside the measured volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy
open Tail (Bound quota)

variable {μ : ProbabilityMeasure (Bit → Bool)} {β : ℝ} {U Z A : Finset Sweep.Site}

theorem Limit.measured (h : Bound μ β) (hz : Z ⊆ U) (ha : A ⊆ U \ Z) :
    CauchySeq (fun m => stage μ U m Z A) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have ht := (Tail.small β A).add (Tail.small β Z)
  rw [add_zero] at ht
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const (show 0 < ε/3 by positivity)).exists
  obtain ⟨L,hl⟩ := fixed μ ha k
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε/3) (by positivity)
  refine ⟨max k N,?_⟩
  intro m hm n hn
  let f := fun l => Pinned.profile μ (block l U) (block k Z) (block k A)
  have hu := hN m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
  have hm' := (h.truncate hz ha (le_trans (le_max_left _ _) hm)).trans_lt hk
  have hn' := (h.truncate hz ha (le_trans (le_max_left _ _) hn)).trans_lt hk
  rw [Real.dist_eq] at hu ⊢
  rw [abs_sub_comm] at hn'
  apply lt_of_le_of_lt (abs_sub_le _ (f m) _)
  apply lt_of_le_of_lt (add_le_add le_rfl (abs_sub_le _ (f n) _))
  unfold f
  linarith only [hu,hm',hn']

theorem converges (h : Bound μ β) (U : Finset Sweep.Site) : Converges μ U := by
  intro Z A
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  have he : (fun m => stage μ U m Z A) =
      (fun m => stage μ (U ∪ Z) m Z (A ∩ (U \ Z))) :=
    funext fun m => Tail.restrict μ U Z A m
  rw [he]
  exact Limit.measured h Finset.subset_union_right (by grind)

theorem tendsto_stage (n : ℕ) (Z A : Finset Sweep.Site) :
    Tendsto (fun k => stage (data (sample n)) (layer n) k Z A) atTop (𝓝 (record n Z A)) :=
  converges (Tail.sampled n) _ Z A

theorem tendsto_info (n : ℕ) (Z A B : Finset Sweep.Site) :
    Tendsto (fun k => Partition.info (stage (data (sample n)) (layer n) k) Z A B)
      atTop (𝓝 (Partition.info (record n) Z A B)) :=
  (converges (Tail.sampled n) _).info_limit Z A B

theorem record_law (n : ℕ) : Partition.Law (layer n) (record n) :=
  (converges (Tail.sampled n) _).law

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane
end
