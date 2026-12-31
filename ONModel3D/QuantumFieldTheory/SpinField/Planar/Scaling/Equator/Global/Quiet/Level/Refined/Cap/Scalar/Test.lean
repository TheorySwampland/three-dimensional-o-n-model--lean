module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Reach.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.FieldSource
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Field

/-! Compact positive sources in one fixed magnetic component.
Only the exponential and its angular translates enter the closed
span. No assertion of cyclicity on the whole physical space is made. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Critical Filter Real Set MeasureTheory
open UniqueCFT.Modular
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open QFTInfra.Foundation (Point)
open scoped Matrix ContDiff

variable {Q : FieldLaw 2} {c θ : ℝ}

structure Test (Q : FieldLaw 2) (c : ℝ) where
  f : RealTest
  support : HasCompactSupport ⇑f
  positive : ∀ x, 0 ≤ f x
  upper : ∀ x ∈ tsupport ⇑f, 0 < x 0
  finite : MemLp (fun w => exp (Level.value c f w)) 2 Q.toMeasure

namespace Test

variable (a : Test Q c)

def wave : space Q := expVector a.finite

def Good (θ : ℝ) := ∀ x ∈ tsupport ⇑a.f, 0 < (tiltMatrix θ *ᵥ x) 0

theorem measurable {D : Set (Point 2)} (h : tsupport ⇑a.f ⊆ D) :
    Measurable[Planar.Recovery.Strong.Magnetic.info D] (Level.value c a.f) := by
  let g := fun _ : Point 2 => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  exact measurable_const.mul (evaluate (f := componentTest 0 a.f)
    (a.support.smul_right (f' := g)) ((tsupport_smul_subset_left ⇑a.f g).trans h))

theorem support_tilt (θ : ℝ) : HasCompactSupport (fun x => a.f (tiltMatrix (-θ) *ᵥ x)) :=
  a.support.comp_homeomorph (tiltPoint (-θ))

def rotated (θ : ℝ) : RealTest :=
  (a.support_tilt θ).toSchwartzMap
    ((a.f.smooth ⊤).comp (Matrix.mulVecLin (tiltMatrix (-θ))).toContinuousLinearMap.contDiff)

theorem rotated_value (θ : ℝ) (w : Field 2) :
    Level.value c (a.rotated θ) w = Level.value c a.f (tiltField θ w) := by
  change c * w (componentTest 0 (a.rotated θ)) = c * tiltField θ w (componentTest 0 a.f)
  rw [tiltField_apply]
  refine congrArg (c * ·) (congrArg w (SchwartzMap.ext fun x => ?_))
  rw [tiltTest_apply,componentTest_apply,componentTest_apply]
  rfl

theorem rotated_support {x : Point 2} (hx : x ∈ tsupport ⇑(a.rotated θ)) :
    tiltMatrix (-θ) *ᵥ x ∈ tsupport ⇑a.f := by
  have hs : tsupport ⇑(a.rotated θ) ⊆ tiltPoint (-θ) ⁻¹' (tsupport ⇑a.f) :=
    closure_minimal (fun _ h => subset_closure h)
      ((isClosed_tsupport _).preimage (tiltPoint (-θ)).continuous)
  exact hs hx

variable (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)

def turn (h : a.Good θ) : Test Q c where
  f := a.rotated θ
  support := a.support_tilt θ
  positive _ := a.positive _
  upper x hx := by
    have he := h _ (a.rotated_support hx)
    rwa [tiltMatrix_tilt,add_neg_cancel,tiltMatrix_id,Matrix.one_mulVec] at he
  finite := by
    simp only [rotated_value]
    exact a.finite.comp_measurePreserving (ht θ)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {j : space Q →ₗᵢ[ℂ] H}

theorem reach (h : a.Good θ) (hθ : θ ∈ Ioo 0 π) (he : AngleReach j S ht) :
    Reach (fun t => UniqueCFT.Modular.unitary S t) (j a.wave) (j (a.turn ht h).wave) θ := by
  have hm := a.measurable (D := tiltSector θ) fun x hx => ⟨a.upper x hx,h x hx⟩
  refine he.step hθ (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp hm)).aestronglyMeasurable (lift_ae a.finite) ?_
  refine (lift_ae (a.turn ht h).finite).trans (.of_eq ?_)
  funext w
  change (exp (Level.value c (a.rotated θ) w) : ℂ) = _
  rw [rotated_value]
  rfl

end Test
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
