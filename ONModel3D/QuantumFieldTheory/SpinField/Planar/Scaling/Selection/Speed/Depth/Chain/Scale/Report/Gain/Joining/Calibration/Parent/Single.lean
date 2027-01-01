module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Unary

/-! On one occupied singleton the occupied layout is exactly the
identity. This removes all casts related to the packet enumeration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Acceleration Finset
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (place translate shift)
open Support (Space Fiber Layout)
open Cluster (child Scheme)
open Precision.Raise (occupied active Record)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u r H δ : ℝ} {n m k : ℕ}
    {P : Fin k → Finset Site} {X : Finset Site} (η : Wide)

theorem on_points {f g : Space F u r X → ℝ} (hf : Tested f) (hg : Tested g)
    (he : ∀ x, f (Support.point η x) = g (Support.point η x)) : f = g := by
  refine hf.ext hg (fun w => ?_)
  obtain ⟨S,hS⟩ := hf
  obtain ⟨T,hT⟩ := hg
  have h := he w
  rw [hS,hT,Support.point,map_smul,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul] at h
  rw [hS,hT]
  exact mul_left_cancel₀ (Slot.price_pos F η.val w.val).ne' h

theorem identity (L : Layout F u u r r P X) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (hk : k = 1) (hs : ∀ i, P i = X) (hc : ∀ i, L.center i = 0)
    (ht : ∀ i, L.scale i = ⟨1,one_pos⟩) (d : ∀ X, Space F u r X) :
    L.product η hA hu (fun i => d (P i)) = d X := by
  subst k
  have he : P = fun _ => X := funext hs
  subst P
  let Q := L.product η hA hu
  let Y := fun _ : Fin 1 => d X
  let Z := Q.toContinuousLinearMap Y 0
  have hz (a) : Z a = L.product η hA hu (fun _ => a) := by
    rw [show Z = Q.toContinuousLinearMap Y 0 from rfl,ContinuousMultilinearMap.toContinuousLinearMap_apply]
    exact congrArg Q (funext fun i => by rw [Subsingleton.elim i 0,Function.update_self])
  rw [← hz]
  apply N.ext
  intro t
  let f := (N.eval (Fiber F u r X)).flip t
  have hf : Tested f := ⟨_,fun _ => rfl⟩
  refine congrFun (on_points η (Turn.tested_slot L η hA hu hf Y 0) hf ?_) (d X)
  intro w
  change f (Z (Support.point η w)) = f (Support.point η w)
  rw [hz,L.product_point]
  refine congrArg (fun a => f (Support.point η a)) (Subtype.ext ?_)
  change Letter.Period.Magnetic.Placement.stack (L.family (fun _ => w)) = w.val
  rw [Support.stack_one,Layout.family,hc,ht,Letter.Period.Magnetic.Placement.place]
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change Letter.Period.Magnetic.Placement.shift 0 (Item.scale ⟨1,one_pos⟩ (w.val.2 i)) = _
  rw [Flow.scale_one]
  cases w.val.2 i <;> simp [Letter.Period.Magnetic.Placement.shift]

variable (g : Scheme F u r H δ m n)
    (z : Site) (i : Grid m) (d : Entries A F (r*(1/2+δ)) r)

set_option maxHeartbeats 800000 in
theorem active_single (a : A) :
    active g η (packet g z i).1 d (fun _ _ => a) =
      d (Register.support (child z i)) (fun _ => a) := by
  refine identity η (Precision.Raise.occupied g (packet g z i).1) g.protect (g.room.trans_lt g.small)
    (card_singleton _) (fun j => ?_) (fun _ => rfl) (fun _ => rfl) (fun X => d X (fun _ => a))
  rw [Precision.Raise.site_child,Parent.occupied]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
