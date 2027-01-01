module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.SinglePair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Child

/-! Regard a local word graph as a product on singleton supports. -/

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

def registered : Support.Layout F u v r r (fun _ : Fin n => {0}) {0} where
  center := L.center
  scale := L.scale
  small := L.small
  period := L.period
  inside i x hx := by
    obtain rfl := Finset.mem_singleton.mp hx
    exact ⟨0,Finset.mem_singleton_self _,by simpa using L.inside i⟩
  apart i j hij x hx y hy := by
    obtain rfl := Finset.mem_singleton.mp hx
    obtain rfl := Finset.mem_singleton.mp hy
    simpa using L.apart i j hij

theorem separate (T : Space F v r {0} →L[ℝ] ℝ) (hT : Initial.Tested T) :
    Initial.Separate (fun V => T ((registered L r).product θ hp hu (fun i => toSingle r (V i)))) := by
  intro V i
  let X := fun k => toSingle r (V k)
  have he (x : Mass F u) :
      (fun j => toSingle r (update V i x j)) = update X i (toSingle r x) := by
    funext j
    by_cases hj : j = i <;> simp [hj,X]
  have hh := Turn.tested_slot (registered L r) θ hp hu hT X i
  obtain ⟨t,ht⟩ := Turn.tested_reindex (Support.single (F := F) (u := u) r)
    Support.measurable_single hh
  refine ⟨t,fun x => ?_⟩
  simp only [he]
  exact ht x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
