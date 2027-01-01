module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Accept

/-! The comparison on a pair of letter arrays tests every matching coloring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
open Finset Network Network.Flow Acceleration
open Turn.Draw (carry_cancel input_injective unmap)
open Register (Packet)
open Precision.Raise (Record lookup word lookup_idle lookup_occupied)
open Recovery.Letter.Restart.Symmetry (Group3 site digit site_add)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (zone)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

open Support (Space Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Precision (Activity)
open Precision.Raise (marked kernel laws applyRows child_free child_cover Covered)
open Precision.Lift (restoreSum)

variable {κ A : Type} {F : Frame κ} {u r H δ t : ℝ} {m n : ℕ}
    {X Y X' Y' B B' : Finset Site} {D E : Finset (Finset Site)}
    {η : Wide} {g : Group3} {z : Site} {β : Group3 →* Equiv.Perm A}

def Duo (η : Wide) (β : Group3 →* Equiv.Perm A) (g : Group3) (z : Site)
    (x : Activity A (Space F u r X) X) (y : Activity A (Space F u r Y) Y) :=
  ∀ c d, Compatible β g z c d → Twin η g (r • embed z) (x c) (y d)

variable {x x' : Activity A (Space F u r X) X} {y y' : Activity A (Space F u r Y) Y}

theorem Duo.add (h : Duo η β g z x y) (h' : Duo η β g z x' y') :
    Duo η β g z (x+x') (y+y') :=
  fun _ _ he => (h _ _ he).add (h' _ _ he)

theorem Duo.zero : Duo η β g z (0 : Activity A (Space F u r X) X)
    (0 : Activity A (Space F u r Y) Y) :=
  fun _ _ _ => Affine.zero

theorem Duo.sum {I J : Type} {S : Finset I} {T : Finset J} (e : ↥S ≃ ↥T)
    {x : I → Activity A (Space F u r X) X} {y : J → Activity A (Space F u r Y) Y}
    (h : ∀ i : ↥S, Duo η β g z (x i.val) (y (e i).val)) :
    Duo η β g z (∑ i ∈ S, x i) (∑ j ∈ T, y j) := by
  intro c d hcd
  rw [← Finset.sum_attach S x,← Finset.sum_attach T y]
  simp only [Finset.sum_apply]
  exact total e (x := fun i => x i.val c) (y := fun j => y j.val d) (fun i => h i c d hcd)

theorem Duo.mass [Fintype A] (e : X.image (travel g z) = Y) (h : Duo η β g z x y) :
    Twin η g (r • embed z) (∑ c, x c) (∑ d, y d) := by
  refine total (Equiv.arrowCongr (along e) (β g)) (fun c => h _ _ ?_)
  intro i j hj
  have he : along e i = j := Subtype.ext hj.symm
  rw [← he]
  exact congrArg (fun k => β g (c k)) ((along e).symm_apply_apply i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
