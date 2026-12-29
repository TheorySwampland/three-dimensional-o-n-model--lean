module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Coordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Transport compact Schwartz tests through the event chart and identify
the spacetime and null coordinates of the resulting window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Set Critical QFTInfra.Foundation UniqueCFT.Geometry
open scoped ContDiff

def windowOf (F : RealTest) : Turn.Event → ℝ := ⇑F ∘ Reading.event.symm

theorem windowOf_smooth (F : RealTest) : ContDiff ℝ ∞ (windowOf F) :=
  F.smooth'.comp Reading.event.symm.contDiff

theorem windowOf_compact {F : RealTest} (hF : HasCompactSupport ⇑F) :
    HasCompactSupport (windowOf F) :=
  hF.comp_homeomorph Reading.event.toHomeomorph.symm

theorem test_windowOf {F : RealTest} (hF : HasCompactSupport ⇑F) :
    Reading.test (windowOf_smooth F) (windowOf_compact hF) = F := by
  ext X
  rw [Reading.test_apply]
  exact congrArg F (Reading.event.symm_apply_apply X)

theorem windowOf_tsupport (F : RealTest) :
    tsupport (windowOf F) = Reading.event '' tsupport ⇑F := by
  change tsupport (⇑F ∘ Reading.event.toHomeomorph.symm) =
    Reading.event.toHomeomorph '' tsupport ⇑F
  rw [tsupport_comp_eq_preimage, Reading.event.toHomeomorph.preimage_symm]

theorem windowOf_inside {D : Set (Point 2)} {F : RealTest} (hF : HasCompactSupport ⇑F) :
    Projection.Inside D F ↔ tsupport (windowOf F) ⊆ Reading.event '' D := by
  rw [windowOf_tsupport, image_subset_image_iff Reading.event.injective]
  exact ⟨fun h => h.2, fun h => ⟨hF, h⟩⟩

theorem location_event (X : Point 2) :
    location 0 (Reading.event X) = Wedge.ofSpaceTime (X 0) (X 1) (X 2) := by
  rw [Reading.event_apply, location, zero_add]
  rfl

def wedgeCoordinates : Point 2 ≃L[ℝ] Wedge.Point :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X => Wedge.ofSpaceTime (X 0) (X 1) (X 2)
      invFun := fun p => ![(p.2.2 - p.1) / 2, (p.2.2 + p.1) / 2, p.2.1]
      left_inv := fun X => by
        funext i
        fin_cases i <;> simp [Wedge.ofSpaceTime]
      right_inv := fun p => by
        refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp [Wedge.ofSpaceTime] <;> ring
      map_add' := fun X Y => by
        refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp [Wedge.ofSpaceTime] <;> ring
      map_smul' := fun c X => by
        refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp [Wedge.ofSpaceTime, smul_eq_mul] <;> ring }

theorem wedgeCoordinates_apply (X : Point 2) :
    wedgeCoordinates X = Wedge.ofSpaceTime (X 0) (X 1) (X 2) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
