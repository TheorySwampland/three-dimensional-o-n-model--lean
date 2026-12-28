module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Magnetic

/-! Pass the conditional information of a white panel across the
exterior vertex boundary of any finite set. Old pins may lie in the
terminal, and the panel uses the same precision in the two laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Window
open Ramp Ramp.Budget.Trial
open UniqueCFT.Entropy
open LayerBridge.Surface (InRegion)
open Relay.Collar (Dominates)

variable {ν μ : Channel.State} {M : ℝ} {P J T V : Finset Site} {Y : Panel}

theorem white (X : ℝ) (hM : 0 ≤ M)
    (hν : InRegion betaChi (neighborhood T) ν) (hμ : InRegion betaChi (neighborhood T) μ)
    (hv : neighborhood T ⊆ V) (h : Dominates ν μ V M)
    (hp : P ⊆ T) (hj : J ⊆ T) (hy : Y.support ⊆ T) :
    cmi (White.H ν X) (truth P) (truth J ∪ Y.read) (truth (neighborhood T \ T)) ≤
      M * cmi (White.H μ X) (truth P) (truth J ∪ Y.read) (truth (neighborhood T \ T)) := by
  have ht := subset_neighborhood T
  have hn : neighborhood (neighborhood T \ (neighborhood T \ T)) ⊆ neighborhood T := by
    rw [Finset.sdiff_sdiff_eq_self ht]
  have hp' : P \ J ⊆ neighborhood T \ (J ∪ (neighborhood T \ T)) := by
    intro i hi
    obtain ⟨hi,hj'⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨ht (hp hi),fun hh => ?_⟩
    exact (mem_sdiff.mp ((mem_union.mp hh).resolve_left hj')).2 (hp hi)
  rw [← record ν,← record μ]
  exact magnetic X hM hν hμ hv h sdiff_subset hn (hj.trans ht) hp'
    (panel_inside (hy.trans ht)) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer
