module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Definition

/-! A finite collection of overlapping true cubes and one white panel.
Each cube sees the previously disclosed truths and the portion of the
common panel inside its twofold enlargement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Screen

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Filter
open Critical NonGaussian Scaling.Equator.Window
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Ramp (Panel Label Table truth sites truth_union sites_union sites_truth sites_read
  truth_disjoint truth_read)


def region (T : Finset Site) (r : ℕ) := T.biUnion fun c => move c (box r)

def wall (c : Site) (r : ℕ) :=
  neighborhood (move c (box (2*r))) \ move c (box (2*r))

def clip (Y : Panel) (V : Finset Site) : Panel := ⟨Y.support ∩ V,Y.weight⟩

def cost (ν : Ramp.Channel.State) (X : ℝ) (c : Site) (r : ℕ) (J : Finset Site)
    (Y : Panel) : ℝ :=
  cmi (Ramp.White.H ν X) (truth (move c (box r)))
    (truth J ∪ Y.read) (truth (wall c r))

def localLaw (c : Site) (r : ℕ) :=
  PhaseDiagram.XY.freeLaw betaChi (move c (box (20*r)))

def Offer (ν : Ramp.Channel.State) : Prop :=
  ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
    ∀ᶠ r : ℕ in atTop, ∀ T : Finset Site, T.card ≤ m → Cover.bounded T r →
      ∃ Y : Panel, Y.Fits (region T (2*r)) L ∧ ∀ c ∈ T, ∀ U ⊆ T,
        cost (localLaw c r) (boxSum ν r) c r
          (region U r ∩ move c (box (2*r))) (clip Y (move c (box (2*r)))) ≤ ε

def Transfer (ν : Ramp.Channel.State) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ r : ℕ in atTop, ∀ c : Site,
    ∀ J ⊆ move c (box (2*r)), ∀ Y : Panel, Y.support ⊆ move c (box (2*r)) →
      (∀ x ∈ Y.support, 0 ≤ Y.weight x) →
      cost ν (boxSum ν r) c r J Y ≤ M * cost (localLaw c r) (boxSum ν r) c r J Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Screen
end
