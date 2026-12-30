module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Root

/-! The square reference amplitude cancels the half-space multiplier
of the angular rotation. Only the chosen coordinate changes in a
product vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row hit)
open Stiffness.Markov (level upper lower mirror reindex)
open Planar.Recovery.Plane.Sheet.Mirror (Gate)
open Thermal.Exclusion.Detection.Positive (square)
open Positive.Rank (bottom coord)
open scoped InnerProductSpace

variable {h : ℕ} {s t : Finset Bit} {x y : Row s}

open Thermal.Exclusion.Detection.Positive (amplitude cube)
open Function
open Positive.Disk (Exterior)
open Positive.Rank (Patch)

theorem column_change (hs : Within h s) (B : Gate x y) (σ : SpinConfiguration 2) :
    Positive.Square.column h (oriented (B.change σ)) = Positive.Square.column h (oriented σ) := by
  ext z
  have he : fillRegion (square h) (oriented (B.change σ)) z =
      fillRegion (square h) (oriented σ) z := by
    funext v
    by_cases hv : v ∈ square h
    · rw [fillRegion,fillRegion,dite_eq_left hv,dite_eq_left hv]
    rw [fillRegion,fillRegion,dite_eq_right hv,dite_eq_right hv,hs.unchanged B σ hv]
  change amplitude (cube h) (Positive.energy h)
      (overwrite (Positive.embed h) (Positive.project h (oriented (B.change σ))) z) =
    amplitude (cube h) (Positive.energy h)
      (overwrite (Positive.embed h) (Positive.project h (oriented σ)) z)
  rw [← Positive.project_fill,← Positive.project_fill,he]

theorem weight_change (hh : 1 ≤ h) (hs : Within h s) (B : Gate x y) (σ : SpinConfiguration 2) :
    B.factor (reindex (mirror 0 0) σ) * Positive.Disk.weight h (oriented (B.change σ)) =
      Positive.Disk.weight h (oriented σ) := by
  have hb : 0 < B.factor (reindex (mirror 0 0) σ) :=
    Equator.Plane.Bridge.sideFactor_pos ..
  simp only [Positive.Disk.weight,Positive.Rank.element,ContinuousMap.coe_mk,ContinuousMap.one_apply]
  rw [column_change hs,change_root hh hs,← mul_div_assoc,mul_div_mul_left _ _ hb.ne']

theorem exterior_change (hs : Within h s) (B : Gate x y) (U : Exterior h)
    (σ : SpinConfiguration 2) : U.val (oriented (B.change σ)) = U.val (oriented σ) :=
  U.property fun _ hv => hs.unchanged B σ hv.2

def slide (h : ℕ) (B : Gate x y) : C(Positive.Config (Patch h),Positive.Config (Patch h)) :=
  ⟨fun w i => if exchange i.val ∈ area s then rotateSpin (B.rot (exchange i.val)) (w i)
      else w i,by
    refine continuous_pi fun i => ?_
    by_cases hi : exchange i.val ∈ area s
    · simp only [ite_eq_left hi]
      exact (rotateSpin _).continuous.comp (continuous_apply i)
    simp only [ite_eq_right hi]
    exact continuous_apply i⟩

theorem coord_change (B : Gate x y) (σ : SpinConfiguration 2) :
    coord h (oriented (B.change σ)) = slide h B (coord h (oriented σ)) := rfl

theorem product_change (hh : 1 ≤ h) (hs : Within h s) (B : Gate x y)
    (U : Exterior h) (f : Positive.Test (Patch h)) (σ : SpinConfiguration 2) :
    B.factor (reindex (mirror 0 0) σ) * Positive.Disk.vector U f (oriented (B.change σ)) =
      Positive.Disk.vector U (f.comp (slide h B)) (oriented σ) := by
  rw [Positive.Disk.vector_apply,Positive.Disk.vector_apply,mul_left_comm,weight_change hh hs]
  simp only [Positive.Disk.product,ContinuousMap.mul_apply,ContinuousMap.comp_apply,
    exterior_change hs,coord_change]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
