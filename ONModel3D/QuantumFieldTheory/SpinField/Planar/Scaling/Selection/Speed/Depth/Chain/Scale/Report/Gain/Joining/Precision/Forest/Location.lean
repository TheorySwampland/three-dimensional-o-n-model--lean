module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Layout
import Mathlib.Tactic.Linarith

/-! Use the actual chart of every graph measure. The registered
layout gives separation of full reading balls across inputs,
including the holes in which each input has its own descendants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network Network.Flow
open Acceleration.Support (Fiber)
open Finset (univ)

variable {κ : Type} {F : Frame κ} {u v r s L : ℝ} {n : ℕ}
    {P : Fin n → Finset Site} {Y : Finset Site}
    (A : Acceleration.Support.Layout F u v r s P Y)
    (w : ∀ i, Fiber F u r (P i))

theorem location_apart (i j : Fin n) (h : i ≠ j)
    (k : Fin (A.family w i).1) (l : Fin (A.family w j).1) :
    Apart F.protect F.ratio.val ((A.family w i).2 k) ((A.family w j).2 l) := by
  obtain ⟨x,hx,he⟩ := A.leg w i k
  obtain ⟨y,hy,hf⟩ := A.leg w j l
  have hs : (A.scale i).val*u + (A.scale j).val*u ≤ ‖A.atSite i x - A.atSite j y‖ :=
    A.apart i j h x hx y hy
  let c := ((A.family w i).2 k).center
  let d := ((A.family w j).2 l).center
  have ht := (dist_triangle (A.atSite i x) c (A.atSite j y)).trans
    (add_le_add_right (dist_triangle c d (A.atSite j y)) _)
  rw [dist_comm (A.atSite i x) c] at ht
  simp only [dist_eq_norm,c,d] at ht
  unfold Apart
  exact lt_of_lt_of_le (by linarith only [he,hf,hs,ht]) (Current.Multiple.norm_le_radius _)

theorem separated (hA : 0 ≤ F.protect) (hL : 2*L ≤ F.protect) :
    (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => region F.protect F.ratio.val L (picture (A.family w i)) none) :=
  fun _ _ _ _ h => apart hA F.ratio_ge hL (location_apart A w _ _ h)

theorem registration (hA : 0 ≤ F.protect) (hL : L ≤ F.protect) (hu : u ≤ 2) (i : Fin n) :
    Registered F.protect F.ratio.val L ((A.scale i).val*2) (A.family w i) :=
  registered_place (w i).property hA hL hu (A.center i) (A.scale i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
