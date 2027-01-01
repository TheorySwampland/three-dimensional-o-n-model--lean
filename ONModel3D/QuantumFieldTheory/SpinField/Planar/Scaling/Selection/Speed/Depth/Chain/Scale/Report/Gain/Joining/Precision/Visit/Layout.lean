module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Geometry

/-! Use the same numbering of the product cells for the
magnetic product and for every private letter assignment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    (L : Layout F u v n) (H : Layout F q u k)

def joinIndex (n k : ℕ) := (Equiv.sigmaEquivProd (Fin n) (Fin k)).trans finProdFinEquiv

def together : Layout F q v (n*k) where
  center x := position L H (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
  scale x := size L H (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
  small x := (mul_le_of_le_one_right (L.scale (finProdFinEquiv.symm x).1).property.le
    (H.small _)).trans (L.small _)
  period x := by
    obtain ⟨p,hp⟩ := L.period (finProdFinEquiv.symm x).1
    obtain ⟨w,hw⟩ := H.period (finProdFinEquiv.symm x).2
    refine ⟨p+w,?_⟩
    rw [zpow_add₀ F.period_pos.ne',← hp,← hw]
    rfl
  inside x := contained L H _ _
  apart x y h := separated L H (finProdFinEquiv.symm.injective.ne h)

theorem frame (i : Fin n) (j : Fin k) :
    frameAt (together L H) (finProdFinEquiv (i,j)) =
      Letter.Period.Magnetic.Initial.Place.compose (frameAt L i) (frameAt H j) := by
  simp only [frameAt,together,Equiv.symm_apply_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
