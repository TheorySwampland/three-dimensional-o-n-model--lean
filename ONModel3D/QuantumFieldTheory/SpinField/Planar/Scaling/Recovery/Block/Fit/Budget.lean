module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Ring

/-! The covering panels control the cost of the full rectangular record
once the thin discarded layer is paid for. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Fit

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Filter
open Critical NonGaussian Scaling.Equator.Window
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Ramp (Panel Label Table truth sites truth_union sites_union sites_truth sites_read
  truth_disjoint truth_read)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open Screen (region Separates)

open Stress.Fixed.Construction.Displacement
open Recovery.Layer (panelCost)

variable {ν : Ramp.Channel.State} {M L n k r : ℕ} {H ε : ℝ} {e : Site × Site}

theorem inner_budget (hν : IsFreeBoundaryState betaChi ν)
    (h : Size e n M) (hr : 1 ≤ r) (hk : 100*r ≤ k)
    (hn : k ≤ n) (hl : n ≤ L*r) (hs : Ready hν M L r H (ε/2))
    (hi : ∀ B : Finset Site, Disjoint B (rect (inflate (erode e k) (12*n))) →
      Report.Layer.cmi ν ∅ B (rect (inflate (erode e k) k)) ≤
        Report.Layer.cmi ν ∅ B (rect (erode e k)) + ε/2) :
    Budget ν (boxSum ν r) H ε (rect (erode e (k/2)) \ rect (erode e (2*k))) (rect e)
      (neighborhood (rect (inflate e (12*n))) \ rect (inflate e (12*n))) := by
  obtain ⟨T,ht,hc,ha,hb⟩ := Cover.thin_inner h hr hk hn hl
  have hu : region T (2*r) ⊆ rect (erode e (k/2)) \ rect (erode e (2*k)) :=
    biUnion_subset.mpr ha
  obtain ⟨Y,hy,hY⟩ := hs T ht hb
  refine ⟨Y,⟨hy.1.trans hu,hy.2⟩,?_⟩
  have hh := inner hc (hu.trans sdiff_subset) n
  have hf := Screen.account hν hh hy (hY _ _ _ hh)
  have hg := hi (neighborhood (rect (inflate e (12*n))) \ rect (inflate e (12*n)))
    (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (contained e _ _ hy))
  rw [restore] at hg
  exact hg.trans ((add_le_add_left hf _).trans_eq (by rw [add_assoc,add_halves]))

theorem outer_budget (hν : IsFreeBoundaryState betaChi ν)
    (h : Size e n M) (hr : 1 ≤ r) (hk : 100*r ≤ k)
    (hn : k ≤ n) (hl : n ≤ L*r) (hs : Ready hν M L r H (ε/2))
    (hi : Report.Layer.cmi ν ∅ (rect (erode e (12*n))) (rect (inflate e (12*n)) \ rect e) ≤
      Report.Layer.cmi ν ∅ (rect (erode e (12*n)))
        (rect (inflate e (12*n)) \ rect (inflate e k)) + ε/2) :
    Budget ν (boxSum ν r) H ε (rect (inflate e (2*k)) \ rect (inflate e (k/2)))
      (rect (inflate e (12*n)) \ rect e) (rect (erode e (12*n))) := by
  obtain ⟨T,ht,hc,ha,hb⟩ := Cover.outer h hr hk hn hl
  have hu : region T (2*r) ⊆ rect (inflate e (2*k)) \ rect (inflate e (k/2)) :=
    biUnion_subset.mpr ha
  obtain ⟨Y,hy,hY⟩ := hs T ht hb
  refine ⟨Y,⟨hy.1.trans hu,hy.2⟩,?_⟩
  have hh := outer hc hu n
  have hf := Screen.account hν hh hy (hY _ _ _ hh)
  exact hi.trans ((add_le_add_left hf _).trans_eq (by rw [add_assoc,add_halves]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Fit
end
