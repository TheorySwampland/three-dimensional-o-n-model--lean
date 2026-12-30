module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Scale
import Mathlib.Tactic.Linarith

/-! Room on the two nested fine boxes and in every backward
dependency path. The radius constant is chosen before the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (combine)
open Reflect (slice partialField windowField)
open Block (width_pos)

variable {m s c M M' L L' R l : ℕ}

theorem Ratio.fits (h : Ratio (width m) M' M L' L) (hm : threshold s c ≤ M)
    (hl : 1 ≤ L) (he : l ≤ 2*L) (hr : 10*M*L^4 ≤ R) :
    Fits m l (s*(c*L^3+1)) (M*L^4/2) L' L (M'*L'^4) (M*L^4) (2*width m*R) R := by
  rw [Nat.mul_assoc] at hr
  have hw := capacity hm hl
  have h₀ : m ≤ width m := by unfold width; omega
  have h₁ : m ≤ width m*R :=
    h₀.trans (Nat.le_mul_of_pos_right _ (show 0 < R by omega))
  have h₂ := Nat.mul_le_mul_right (width m) (show 2*L ≤ R by omega)
  refine ⟨hr,horizon hm hl he,by omega,by omega,
    h.pad.trans (Nat.mul_le_mul_right _ (by omega)),h.fine (by omega),?_,?_,?_⟩
  · unfold combine
    rw [Nat.add_mul]
    have := h.pad
    omega
  · unfold combine
    linarith only [h₁,h₂,Nat.zero_le L',Nat.zero_le (width m*R)]
  unfold combine
  linarith only [h₁]

theorem Fits.path_small {H d a a' R' : ℕ} (h : Fits m l H d L' L a' a R' R) :
    H*l+l ≤ R := by
  have hp := h.path
  have hw := h.wide
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
