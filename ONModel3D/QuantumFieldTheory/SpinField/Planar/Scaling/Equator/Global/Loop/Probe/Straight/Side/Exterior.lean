module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Exterior.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Region
import Mathlib.Tactic.Linarith

/-! Remove all fine digits inside the selected window. The cost is uniform in
the size and precision of the surrounding window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy
open Plane (Bit block data entropy)
open Plane.Tail (Bound quota)
open NonGaussian (betaChi)

variable {ν : Plane.Weight.State}

private theorem fine (h : Bound (data ν) betaChi) {A B : Finset Sweep.Site}
    (hA : A ⊆ B) {k m : ℕ} (hk : k ≤ m) :
    |regionEntropy (data ν) (block m B \ block k A) -
      regionEntropy (data ν) (block m (B \ A))| ≤ quota betaChi A k := by
  have hd : Disjoint (block m (B \ A)) (block m A \ block k A) :=
    (Plane.block_disjoint m disjoint_sdiff_self_left).mono_right Finset.sdiff_subset
  have hu : block m (B \ A) ∪ (block m A \ block k A) = block m B \ block k A := by
    rw [Plane.block_sdiff]
    have ha := Plane.block_mono (le_refl m) hA
    have hb := Plane.block_mono hk (Finset.Subset.refl A)
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.elim (fun h => ⟨h.1,fun hi => h.2 (hb hi)⟩)
      (fun h => ⟨ha h.1,h.2⟩),
      fun h => if hi : i ∈ block m A then .inr ⟨hi,h.2⟩ else .inl ⟨h.1,hi⟩⟩
  exact (regionEntropy_abs_sub _ hd hu).trans
    (Plane.Tail.price_le (regionEntropy_submodular _) (regionEntropy_empty _) h.region A hk)

theorem exterior (hν : IsFreeBoundaryState betaChi ν) : ExteriorDecay (entropy ν) := by
  intro A
  have h := Plane.Tail.free hν
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := ((Plane.Tail.small betaChi A).eventually_lt_const
    (show 0 < ε/4 by positivity)).exists
  obtain ⟨u,hu⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp (Exterior.bit_decay hν (block k A))) (ε/4) (by positivity))
  filter_upwards [eventually_ge_atTop (A ∪ u.image Prod.fst)] with B hB
  have ha : A ⊆ B := Finset.subset_union_left.trans hB
  have hh : |entropy ν A + entropy ν B - entropy ν (B \ A)| ≤ ε/4 + 2 * quota betaChi A k := by
    refine le_of_tendsto ((((h.tendsto A).add (h.tendsto B)).sub
      (h.tendsto (B \ A))).abs) ?_
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (u.sup Prod.snd + 1)]
      with m hm hn
    have hu' : u ⊆ block m B := by
      intro i hi
      exact Plane.mem_block.mpr ⟨hB (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)),
        (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hi)).trans_le hn⟩
    have hr := hu _ hu'
    rw [Real.dist_eq, sub_zero] at hr
    exact abs_le.mpr (by
      have hp := abs_le.mp (fine h ha hm)
      have hq := abs_le.mp (h.increment A hm)
      have ht := abs_le.mp hr.le
      constructor <;> linarith only [hp.1, hp.2, hq.1, hq.2, ht.1, ht.2])
  rw [Real.dist_eq, sub_zero]
  exact hh.trans_lt (by linarith only [hk,hε])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
