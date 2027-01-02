module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Cayley
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Orthogonal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Rotation in the half-space becomes the time-axis conformal motion
by conjugation with the Cayley reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}

open scoped Matrix

def tilt (t : ℝ) (z : Coord) : Coord := ⟨z.unit,z.sq,tiltMatrix t *ᵥ z.p⟩

theorem rotated (d : Scalar.Law Q c Δ) (ht : f.Good t) :
    Maps Δ f (f.turn d.tilts ht) (tilt t) := by
  have hu : (f.turn d.tilts ht).Good (-t) := fun _ hx =>
    f.upper _ (f.rotated_support (θ := t) hx)
  have he : (f.turn d.tilts ht).turn d.tilts hu = f := by
    refine Test.ext (SchwartzMap.ext fun x => ?_)
    change f.f (tiltMatrix (-t) *ᵥ (tiltMatrix (- -t) *ᵥ x)) = f.f x
    rw [neg_neg,tiltMatrix_cancel]
  have h (θ : ℝ) (a : Test Q c) (ha : a.Good θ) :
      Push Δ a (a.turn d.tilts ha) (tilt θ) := by
    refine changes fun x _ => ⟨tiltMatrix θ *ᵥ x,1,one_pos,fun r => ?_,?_⟩
    · rw [mul_one]
      refine Coord.ext rfl ?_ ?_
      · change r*Cayley.height x = r*Cayley.height (tiltMatrix θ *ᵥ x)
        rw [Mode.height (tiltMatrix_orthogonal θ)]
      change tiltMatrix θ *ᵥ (r • x) = r • (tiltMatrix θ *ᵥ x)
      rw [Matrix.mulVec_smul]
    change a.f (tiltMatrix (-θ) *ᵥ (tiltMatrix θ *ᵥ x)) = _
    rw [tiltMatrix_cancel,one_rpow,one_mul]
  have hm := h (-t) _ hu
  rw [he] at hm
  refine maps_of_inverse (h t _ ht) hm fun z => Coord.ext rfl rfl ?_
  change tiltMatrix t *ᵥ (tiltMatrix (-t) *ᵥ z.p) = _
  rw [tiltMatrix_tilt,add_neg_cancel,tiltMatrix_id,Matrix.one_mulVec]

def time (t : ℝ) (z : Coord) : Coord :=
  ⟨(z.unit+z.sq)/2 + cos t * ((z.unit-z.sq)/2) - sin t * z.p 0,
   (z.unit+z.sq)/2 - cos t * ((z.unit-z.sq)/2) + sin t * z.p 0,
   ![cos t * z.p 0 + sin t * ((z.unit-z.sq)/2), z.p 1,z.p 2]⟩

theorem conjugate (t : ℝ) (z : Coord) : cayley (tilt t (cayley z)) = time t z := by
  refine Coord.ext ?_ ?_ ?_
  · simp [time,cayley,tilt,tiltMatrix_two]
    ring
  · simp [time,cayley,tilt,tiltMatrix_two]
    ring
  ext i
  fin_cases i <;> simp [time,cayley,tilt,tiltMatrix_one,tiltMatrix_zero,tiltMatrix_two]
  ring

theorem timed (d : Scalar.Law Q c Δ) (ht : (Cayley.transform d f).Good t) :
    Maps Δ f (Cayley.transform d ((Cayley.transform d f).turn d.tilts ht)) (time t) :=
  (((transformed d f).then_move (rotated d ht)).then_move (transformed d _)).replace (conjugate t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
