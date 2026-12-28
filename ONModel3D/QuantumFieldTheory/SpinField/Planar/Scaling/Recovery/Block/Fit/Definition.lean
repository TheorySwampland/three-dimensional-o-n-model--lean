module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Frame

/-! Local panel and finite record cost bounds. -/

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

variable {ν : Ramp.Channel.State}

def Ready (hν : IsFreeBoundaryState betaChi ν) (M L r : ℕ) (H ε : ℝ) : Prop :=
  ∀ T : Finset Site, T.card ≤ Cover.count M L → Cover.bounded T r →
    ∃ Y : Panel, Y.Fits (region T (2*r)) H ∧ ∀ A B D : Finset Site,
      Separates T r A B D →
      cmi (Ramp.White.table hν (boxSum ν r)).H (truth B) Y.read (truth A) ≤ ε

def Budget (ν : Ramp.Channel.State) (X H ε : ℝ) (V A B : Finset Site) : Prop :=
  ∃ Y : Panel, Y.Fits V H ∧ Report.Layer.cmi ν ∅ B A ≤ (panelCost ν X Y B).toReal + ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Fit
end
