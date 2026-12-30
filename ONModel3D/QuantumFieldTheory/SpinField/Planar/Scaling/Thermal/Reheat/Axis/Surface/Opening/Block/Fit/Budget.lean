module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit.Account
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Frame
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Ring

/-! A common panel on the cover gives predictions for every remote
bounded test after paying the cost of the six discarded faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram UniqueCFT.Entropy
open Critical NonGaussian Equator.Window
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Ramp (Panel truth)
open Recovery.Block (Size inflate erode)
open Recovery.Block.Screen (region Separates)
open Recovery.Block.Fit (inner outer erode_subset subset_inflate restore contained outer_room)
open Guard (information)

def Ready (β : Length.Band) (M L r : ℕ) (H ε : ℝ) : Prop :=
  ∀ T : Finset Site, T.card ≤ Recovery.Block.Cover.count M L → Recovery.Block.Cover.bounded T r →
    ∃ Y : Panel, Y.Fits (region T (2*r)) H ∧ ∀ A B D : Finset Site,
      Separates T r A B D →
      cmi (Ramp.White.H (XY.freeState β) (boxSum (XY.freeState β) r)) (truth B) Y.read (truth A) ≤ ε

def Budget (ν : Ramp.Channel.State) (X H d : ℝ) (V A B : Finset Site) : Prop :=
  ∃ Y : Panel, Y.Fits V H ∧ Infrared.Panel.Reads ν X Y A B d

variable {β : Length.Band} {M L n k r : ℕ} {H d : ℝ} {e : Site × Site}

theorem inner_budget (hd : 0 < d)
    (h : Size e n M) (hr : 1 ≤ r) (hk : 100*r ≤ k)
    (hn : k ≤ n) (hl : n ≤ L*r) (hs : Ready β M L r H (d^4/8/2))
    (hi : ∀ B : Finset Site, Disjoint B (rect (inflate (erode e k) (12*n))) →
      information β ∅ B (rect (inflate (erode e k) k)) ≤
        information β ∅ B (rect (erode e k)) + d^4/8/2) :
    Budget (XY.freeState β) (boxSum (XY.freeState β) r) H d (rect (erode e (k/2)) \ rect (erode e (2*k))) (rect e)
      (neighborhood (rect (inflate e (12*n))) \ rect (inflate e (12*n))) := by
  obtain ⟨T,ht,hc,ha,hb⟩ := Recovery.Block.Cover.thin_inner h hr hk hn hl
  have hu : region T (2*r) ⊆ rect (erode e (k/2)) \ rect (erode e (2*k)) :=
    biUnion_subset.mpr ha
  obtain ⟨Y,hy,hY⟩ := hs T ht hb
  refine ⟨Y,⟨hy.1.trans hu,hy.2⟩,?_⟩
  have hh := inner hc (hu.trans sdiff_subset) n
  have hg := hi (neighborhood (rect (inflate e (12*n))) \ rect (inflate e (12*n)))
    (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (contained e _ _ hy))
  rw [restore] at hg
  exact account ((hy.1.trans hu).trans (sdiff_subset.trans (erode_subset e _)))
    (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (subset_inflate e _ hx)) hd hg
    (hY _ _ _ hh)

theorem outer_budget (hd : 0 < d)
    (h : Size e n M) (hr : 1 ≤ r) (hk : 100*r ≤ k)
    (hn : k ≤ n) (hl : n ≤ L*r) (hs : Ready β M L r H (d^4/8/2))
    (hi : information β ∅ (rect (erode e (12*n))) (rect (inflate e (12*n)) \ rect e) ≤
      information β ∅ (rect (erode e (12*n)))
        (rect (inflate e (12*n)) \ rect (inflate e k)) + d^4/8/2) :
    Budget (XY.freeState β) (boxSum (XY.freeState β) r) H d (rect (inflate e (2*k)) \ rect (inflate e (k/2)))
      (rect (inflate e (12*n)) \ rect e) (rect (erode e (12*n))) := by
  obtain ⟨T,ht,hc,ha,hb⟩ := Recovery.Block.Cover.outer h hr hk hn hl
  have hu : region T (2*r) ⊆ rect (inflate e (2*k)) \ rect (inflate e (k/2)) :=
    biUnion_subset.mpr ha
  obtain ⟨Y,hy,hY⟩ := hs T ht hb
  refine ⟨Y,⟨hy.1.trans hu,hy.2⟩,?_⟩
  have hh := outer hc hu n
  exact account ((hy.1.trans hu).trans (outer_room e hn))
    (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (erode_subset e _ hy)) hd hi
    (hY _ _ _ hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit
end
