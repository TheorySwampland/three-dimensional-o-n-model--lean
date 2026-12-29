module

public import UniqueCFT.Entropy.Contact.Basis

/-! Index finite test windows by a common countable basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Contact

open Filter TopologicalSpace Set Metric
open UniqueCFT.Entropy.Sweep

/-- Finite unions of basic open sets are cofinal among compact
subsets of an arbitrary open test region. -/
theorem index {A K : Set ℂ} (ha : IsOpen A) (hk : IsCompact K) (hs : K ⊆ A) :
    ∃ p : ProbeIndex, K ⊆ probeBase p ∧ closure (probeBase p) ⊆ A := by
  classical
  let b : Set (countableBasis ℂ) := {W | closure W.val ⊆ A}
  let c (W : countableBasis ℂ) := W.val
  have hc : K ⊆ ⋃ W ∈ b, c W := by
    intro z hz
    obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ha.mem_nhds (hs hz))
    obtain ⟨V,hv,hz',hi⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open
      (mem_ball_self hr) isOpen_ball
    have hv' : closure V ⊆ A :=
      (closure_minimal (hi.trans ball_subset_closedBall) isClosed_closedBall).trans hh
    exact mem_iUnion₂.mpr ⟨⟨V,hv⟩,hv',hz'⟩
  obtain ⟨t,ht,hf,hg⟩ := hk.elim_finite_subcover_image
    (fun W _ => isOpen_of_mem_countableBasis W.property) hc
  refine ⟨hf.toFinset,?_,?_⟩
  · rw [probeBase,Finite.coe_toFinset]
    exact hg
  rw [probeBase,Finite.coe_toFinset,hf.closure_biUnion]
  exact iUnion₂_subset fun _ h => ht h

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
