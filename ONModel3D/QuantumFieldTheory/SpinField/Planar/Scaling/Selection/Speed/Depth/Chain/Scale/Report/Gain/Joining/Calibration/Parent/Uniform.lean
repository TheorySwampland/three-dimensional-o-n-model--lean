module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Linear

/-! Choose a spacing and a budget before the stationary law varies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic.Packing (Grid)
open Register (Packet support output)
open Cluster (child child_mem child_output Scheme)
open Support (Space)
open Precision.Raise (Record word)
open Precision.Activity (size)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical
open Precision.Raise (shrinkCost)

variable {κ : Type} {F : Frame κ} {u r γ δ : ℝ} {m : ℕ} {η : Wide}

def length (h : Slot.Room F u η γ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hr : r = (Slot.scale F ℓ).val) (hδ : 0 < δ) (he : 1/2+δ+u ≤ 1) :
    Length F u r δ where
  index := ℓ-1
  spacing := by simpa only [Nat.sub_add_cancel hℓ] using hr
  edge := he
  slack := hδ
  lower := h.lower
  ratio := by nlinarith only [h.fit.protect,h.fit.ratio]

def rate (F : Frame κ) (η : Wide) (r : ℝ) (S : Finset (Grid m)) (i : Grid m)
    (K : ℝ) :=
  (Real.exp η.val * shrinkCost F η (width m:ℝ)⁻¹ ^ (1+(S.erase i).card)) *
    (Real.exp η.val * (Real.exp η.val * (shrinkCost F η r * K)^(S.erase i).card))

def ceiling (F : Frame κ) (η : Wide) (r : ℝ) (S : Finset (Grid m)) (K : ℝ) (n : ℕ) :=
  max 1 (2 * (∑ i : Grid m, rate F η r S i K) +
    (Fintype.card (Grid m):ℝ) * Cluster.overhead F η n m)

theorem ceiling_one (F : Frame κ) (η : Wide) (r : ℝ) (S : Finset (Grid m))
    (K : ℝ) (n : ℕ) : 1 ≤ ceiling F η r S K n := le_max_left _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
