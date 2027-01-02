module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Point

/-! Extend a selected list of sites by empty cells without changing the location of a single update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber point unit slot toSlot)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne)
open scoped Classical Topology

variable {κ A : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site} {θ : Wide} {M ℓ n : ℕ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

def put (Y : Finset Site) (e : A) (x : Fin Y.card → A) (i : ↥X) :=
  if hi : i.val ∈ Y then x (Y.equivFin ⟨i.val,hi⟩) else e

def index (h : Y ⊆ X) (i : Fin Y.card) : ↥X :=
  ⟨(Y.equivFin.symm i).val,h (Y.equivFin.symm i).property⟩

theorem put_index (h : Y ⊆ X) (e : A) (x : Fin Y.card → A) (i : Fin Y.card) :
    put Y e x (index h i) = x i := by
  simp only [put,index,dite_eq_left (Y.equivFin.symm i).property,Subtype.coe_eta,
    Equiv.apply_symm_apply]

theorem put_update (h : Y ⊆ X) (e : A) (x : Fin Y.card → A) (i : Fin Y.card) (a : A) :
    put Y e (update x i a) = update (put Y e x) (index h i) a := by
  funext j
  by_cases hj : j = index h i
  · subst j
    rw [put_index,update_self,update_self]
  rw [update_of_ne hj,put,put]
  split
  · rename_i hy
    rw [update_of_ne]
    intro he
    apply hj
    apply Subtype.ext
    exact congrArg (fun a : ↥Y => a.val) (Y.equivFin.eq_symm_apply.mpr he)
  rfl

theorem put_point (θ : Wide) (x : Fin Y.card → Fiber F u r {0}) :
    put (X := X) Y (point θ (unit F u r {0})) (fun i => point θ (x i)) =
      fun j => point θ (put Y (unit F u r {0}) x j) := by
  funext j
  unfold put
  split <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion
end
