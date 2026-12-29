module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convergence of unpinned finite-region angle entropy with an explicit bound independent of volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Tail

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy
open Weight (price factor)

variable {ν : Weight.State} {β : ℝ} {A : Finset Sweep.Site} {k m : ℕ}

theorem Bound.increment {μ : ProbabilityMeasure (Bit → Bool)} (h : Bound μ β)
    (A : Finset Sweep.Site) (hk : k ≤ m) :
    |regionEntropy μ (block m A) - regionEntropy μ (block k A)| ≤ quota β A k :=
  (regionEntropy_abs_sub μ disjoint_sdiff_self_right
    (Finset.union_sdiff_of_subset (block_mono hk (Finset.Subset.refl A)))).trans
    (price_le (regionEntropy_submodular μ) (regionEntropy_empty μ) h.region A hk)

theorem Bound.tendsto (h : Bound (data ν) β) (A : Finset Sweep.Site) :
    Tendsto (fun k => regionEntropy (data ν) (block k A)) atTop (𝓝 (entropy ν A)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_tendsto_0' _ ?_ (small β A)
  intro k m hk
  rw [dist_comm,Real.dist_eq]
  exact h.increment A hk

theorem Bound.error (h : Bound (data ν) β) (A : Finset Sweep.Site) (k : ℕ) :
    |entropy ν A - regionEntropy (data ν) (block k A)| ≤ quota β A k :=
  le_of_tendsto (((h.tendsto A).sub_const _).abs)
    ((eventually_ge_atTop k).mono fun _ hm => h.increment A hm)

theorem Bound.total (h : Bound (data ν) β) (A : Finset Sweep.Site) :
    entropy ν A ≤ quota β A 0 := by
  have h₀ : block 0 A = ∅ := by simp [block]
  simpa only [h₀,regionEntropy_empty,sub_zero] using (abs_le.mp (h.error A 0)).2

theorem Bound.nonneg (h : Bound (data ν) β) (A : Finset Sweep.Site) :
    0 ≤ entropy ν A :=
  ge_of_tendsto (h.tendsto A) (.of_forall fun _ => regionEntropy_nonneg _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Tail
end
