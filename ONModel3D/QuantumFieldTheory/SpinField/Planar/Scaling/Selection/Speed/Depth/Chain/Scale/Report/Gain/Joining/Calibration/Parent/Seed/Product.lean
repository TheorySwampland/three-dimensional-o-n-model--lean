module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Product

/-! Test each singleton slot separately before passing from points to normal measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed

open Network Network.Flow Acceleration Function
open Slot (Mass Local)
open Letter.Period.Magnetic
open Recovery.Letter.Restart.Symmetry (Group3)
open Support (Space Fiber toSingle)
open Turn (Same Paired)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u v : ℝ} {m n : ℕ} {θ : Wide} {g : Group3}
    (L : Placement.Layout F u v n) (r : ℝ)
    (hp : 1 ≤ F.protect) (hu : u < 1/2)

theorem product (V : Fin n → Mass F u) :
    toSingle r (L.product θ hp hu V) =
      (registered L r).product θ hp hu (fun i => toSingle r (V i)) := by
  apply N.ext
  intro t
  let T := (N.eval (Fiber F v r {0})).flip t
  have hh := separate (θ := θ) L r hp hu T ⟨t,fun _ => rfl⟩
  have hv : Initial.Separate (fun W => T (toSingle r (L.product θ hp hu W))) := by
    intro W i
    simp only [T,ContinuousLinearMap.flip_apply,toSingle,N.eval_reindex]
    exact Initial.product_tested L θ hp hu W i _
  refine Letter.Period.Magnetic.Recovery.Seed.separate_eq θ hv hh ?_ V
  intro w
  simp only [comp_apply,Turn.single_point]
  rw [show Slot.point θ ∘ w = fun j => Slot.point θ (w j) from rfl,
    Placement.Layout.product_point,Turn.single_point,Support.Layout.product_point]
  rfl

theorem pair {e : Fin n ≃ Fin n} (h : Turn.Matches g e (registered L r) (registered L r))
    {V W : Fin n → Mass F u} (hV : ∀ i, Same θ (Symmetry.Cube.push g (V i)) (W (e i))) :
    Paired θ g (toSingle r (L.product θ hp hu V)) (toSingle r (L.product θ hp hu W)) := by
  rw [product,product]
  exact h.product hp hu _ _ fun i => (hV i).single r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
