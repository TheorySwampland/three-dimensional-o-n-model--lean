module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Reach.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Pull
import Mathlib.Tactic.Linarith

/-! Imaginary modular time for a reading that remains above the plane
through a rotation. Splitting a rotation at its midpoint only requires the
open range of angles, even for an overall half turn. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Recovery.Plane (space project)
open Recovery.Plane.Embedding (pull)
open Recovery.Strong.Magnetic (info)
open UniqueCFT.Modular
open scoped Matrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2}

/-- Points that remain in the upper half space through a turn of angle θ. -/
def tiltSector (θ : ℝ) : Set (Point 2) := {y | 0 < y 0 ∧ 0 < (tiltMatrix θ *ᵥ y) 0}

/-- The angular continuation of every square-integrable reading in an open sector. -/
def AngleReach (j : space Q →ₗᵢ[ℂ] H) (S : StandardSubspace H)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure) : Prop :=
  ∀ θ ∈ Ioo 0 π, ∀ Y : Lp ℂ 2 Q.toMeasure, AEStronglyMeasurable[info (tiltSector θ)] (⇑Y) Q.toMeasure →
    Reach (fun t => unitary S t) (j (project Q Y)) (j (project Q (pull (ht θ) Y))) θ

namespace AngleReach

variable {j : space Q →ₗᵢ[ℂ] H} {S : StandardSubspace H}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {θ : ℝ} {X Y Z : Lp ℂ 2 Q.toMeasure} {f : Field 2 → ℂ}

theorem step (ha : AngleReach j S ht) (hθ : θ ∈ Ioo 0 π)
    (hf : AEStronglyMeasurable[info (tiltSector θ)] f Q.toMeasure)
    (hX : ⇑X =ᵐ[Q.toMeasure] f) (hY : ⇑Y =ᵐ[Q.toMeasure] f ∘ tiltField θ) :
    Reach (fun t => unitary S t) (j (project Q X)) (j (project Q Y)) θ := by
  have he : Y = pull (ht θ) X := Lp.ext (hY.trans
    ((Lp.coeFn_compMeasurePreserving X (ht θ)).trans
      ((ht θ).quasiMeasurePreserving.ae_eq_comp hX)).symm)
  rw [he]
  exact ha θ hθ X (hf.congr hX.symm)

theorem turn (ha : AngleReach j S ht) (hθ : θ ∈ Ioc 0 π)
    (hf : AEStronglyMeasurable[info (tiltSector (θ/2))] f Q.toMeasure)
    (hf' : AEStronglyMeasurable[info (tiltSector (θ/2))] (f ∘ tiltField (θ/2)) Q.toMeasure)
    (hX : ⇑X =ᵐ[Q.toMeasure] f) (hZ : ⇑Z =ᵐ[Q.toMeasure] f ∘ tiltField θ) :
    Reach (fun t => unitary S t) (j (project Q X)) (j (project Q Z)) θ := by
  have h : θ/2 ∈ Ioo 0 π := ⟨half_pos hθ.1,(half_lt_self hθ.1).trans_le hθ.2⟩
  have hY : ⇑(pull (ht (θ/2)) X) =ᵐ[Q.toMeasure] f ∘ tiltField (θ/2) :=
    (Lp.coeFn_compMeasurePreserving X (ht _)).trans ((ht _).quasiMeasurePreserving.ae_eq_comp hX)
  have hZ' : ⇑Z =ᵐ[Q.toMeasure] (f ∘ tiltField (θ/2)) ∘ tiltField (θ/2) := by
    refine hZ.trans (.of_eq (funext fun w => ?_))
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,tiltField_add,add_halves]
  have hr := (ha.step h hf hX hY).join (ha.step h hf' hY hZ') h.1 h.1
    (by rw [add_halves]; exact hθ.2)
  rwa [add_halves] at hr

end AngleReach
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
