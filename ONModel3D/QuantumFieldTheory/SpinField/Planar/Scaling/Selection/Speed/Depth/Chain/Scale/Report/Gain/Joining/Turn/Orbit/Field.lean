module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Orbit.Home

/-! Use the closed sector of spatially covariant graph fields. A zero higher-support sector embeds an arbitrary covariant singleton array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow Acceleration
open Slot (Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Calibration.Symmetry
open Support (Space Fiber)
open Acceleration.Bundle (Activity Sheet)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r A : ℝ} {X Y : Finset Site}
    {η θ : Wide} {g : Group3}

def covariantGraph (F : Frame κ) (u r A : ℝ) (η : Wide) :
    AddSubgroup (Activity F u r) where
  carrier := {x | Balanced η A x}
  zero_mem' := by
    intro g X Y _
    rw [ContinuousLinearMap.map_zero,ContinuousLinearMap.map_zero]
    exact paired_zero
  add_mem' := by
    intro x y hx hy g X Y e
    rw [ContinuousLinearMap.map_add,ContinuousLinearMap.map_add]
    exact (hx g X Y e).add (hy g X Y e)
  neg_mem' := by
    intro x hx g X Y e
    rw [ContinuousLinearMap.map_neg,ContinuousLinearMap.map_neg]
    simpa only [neg_one_smul] using (hx g X Y e).smul (-1)

theorem covariantGraph_closed :
    IsClosed (covariantGraph F u r A η : Set (Activity F u r)) := by
  change IsClosed {x : Activity F u r | Balanced η A x}
  simp only [Balanced,Paired,Set.ofPred_forall]
  refine isClosed_iInter fun g => isClosed_iInter fun X => isClosed_iInter fun Y =>
    isClosed_iInter fun _ => isClosed_iInter fun L => isClosed_iInter fun R =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_eq (L.continuous.comp (Bundle.view F u r A X).continuous)
    (R.continuous.comp (Bundle.view F u r A Y).continuous)

theorem covariantGraph_single {x : Sheet Site (Mass F u)}
    (hx : ∀ (g : Group3) i, Same η (Cube.push g (x i)) (x (site g.1 i))) :
    (x,0) ∈ covariantGraph F u r A η := by
  intro g X Y e
  subst Y
  by_cases he : X.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp he
    rw [Finset.image_singleton,Bundle.view_one,Bundle.view_one]
    exact ((hx g i).single r).move i
  have hh : (X.image (site g.1)).card ≠ 1 := by
    rwa [Finset.card_image_of_injective _ (site g.1).injective]
  rw [Bundle.view_zero he,Bundle.view_zero hh]
  exact paired_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
