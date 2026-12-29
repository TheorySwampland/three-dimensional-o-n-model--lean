module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Cut

/-! At fixed readout depth every matrix entry decreases under exterior refinements. No monotonicity of entropy in the volume is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Limit

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy
open Tail (Bound quota)

variable {U Z A : Finset Sweep.Site} {V : ℕ → Finset Bit}

theorem finite (μ : ProbabilityMeasure (Bit → Bool)) (h : Monotone V) (s : Finset Bit) :
    ∃ L, Tendsto (fun m => finiteEntropy μ (V m) s) atTop (𝓝 L) := by
  let M : Matrix (UniqueCFT.Entropy.Pattern s) (UniqueCFT.Entropy.Pattern s) ℝ :=
    Matrix.of fun x y => ⨅ m : ℕ, reduction μ s (V m \ s) x y
  have ht : Tendsto (fun m => reduction μ s (V m \ s)) atTop (𝓝 M) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
    refine tendsto_atTop_ciInf ?_ ?_
    · intro k m hk
      exact reduction_antitone μ x y (sdiff_le_sdiff_right (h hk))
    exact ⟨0, by rintro _ ⟨m,rfl⟩; exact reduction_nonneg μ _ x y⟩
  have hp : M.PosSemidef := isClosed_setOfPred_posSemidef.mem_of_tendsto ht
    (.of_forall fun _ => reduction_posSemidef μ _ _)
  exact ⟨_,tendsto_entropy ht (.of_forall fun _ => (reduction_posSemidef μ _ _).isHermitian)
    hp.isHermitian⟩

theorem fixed (μ : ProbabilityMeasure (Bit → Bool)) (ha : A ⊆ U \ Z) (k : ℕ) :
    ∃ L, Tendsto (fun m => Pinned.profile μ (block m U) (block k Z) (block k A))
      atTop (𝓝 L) := by
  let V := fun m => block m U \ block k Z
  have hv : Monotone V :=
    fun _ _ hk => sdiff_le_sdiff_right (block_mono hk (Finset.Subset.refl U))
  choose L hL using fun p : UniqueCFT.Entropy.Pattern (block k Z) =>
    finite (PinnedLaw μ p) hv (block k A)
  refine ⟨∑ p, UniqueCFT.Entropy.weight μ p * L p,?_⟩
  refine (tendsto_finsetSum Finset.univ fun p _ =>
    (hL p).const_mul (UniqueCFT.Entropy.weight μ p)).congr' ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  have hs := block_mono (le_refl k) ha
  rw [block_sdiff] at hs
  exact (Pinned.profile_of_subset μ (hs.trans (hv hm))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Limit
end
