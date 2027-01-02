module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Field
import Mathlib.Tactic.Linarith

/-! Reflect the third coordinate across the plane at twice the outer radius. This uses the spatial action alone and leaves both spin components unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong
open Critical.Interaction (radius)
open scoped Classical Topology

local notation "Φ" => Field 2
local notation "Ω" => SpinConfiguration 2

variable {μ Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Δ : ℝ}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Set (Point 2)} {X Y : Field 2 → ℝ}

open Planar.Recovery (location)
open Annulus (region beyond)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection translate)
variable {T : ℝ} {b r R : Spacing} {m : ℕ}
open Recovery.Letter.Restart.Symmetry (Space point_linear)
open Meet.Restart.Tagged.Omit (rotate spatial rotation_preserving)

def flip : Space := ⟨1,fun i => decide (i = 2)⟩

def offset (u : ℝ) : Point 2 := fun i => if i = 2 then 4*u else 0

def plane (u : ℝ) : Point 2 ≃ₜ Point 2 :=
  (Homeomorph.subRight (offset u)).trans (point_linear flip).symm.toHomeomorph

theorem plane_apply (u : ℝ) (x : Point 2) (i : Fin 3) :
    plane u x i = if i = 2 then 4*u-x i else x i := by
  change (if decide (i = 2) then -((x-offset u) i) else (x-offset u) i) = _
  by_cases hi : i = 2
  · simp [offset,hi]
  simp [offset,hi]

theorem inverse_plane (u : ℝ) : Function.Involutive (plane u) := by
  intro x
  funext i
  simp only [plane_apply]
  split
  · exact sub_sub_cancel _ _
  rfl

theorem plane_remote (r : Spacing) (x : Point 2) (hx : plane r.val x ∈ region r) :
    x ∈ beyond 0 r.val := by
  have hb : |plane r.val x 2| < r.val := by
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm _ 2).trans (Collision.norm_le_radius _)).trans_lt hx
  rw [plane_apply,ite_eq_left rfl] at hb
  change r.val ≤ Critical.Interaction.radius (x-0)
  rw [sub_zero]
  refine le_trans ?_ ((norm_le_pi_norm x 2).trans (Collision.norm_le_radius _))
  rw [Real.norm_eq_abs]
  exact le_trans (by linarith only [(abs_lt.mp hb).2,show 0 < r.val from r.property] : r.val ≤ x 2)
    (le_abs_self _)

def reflect (u : ℝ) := Meet.Restart.Tagged.Omit.rotate flip ∘ Annulus.move (offset u)

def reverseTest (u : ℝ) (f : SpinTest 2) :=
  SchwartzMap.compSubConstCLM ℝ (offset u) (spatial flip f)

theorem reflected_apply (u : ℝ) (f : SpinTest 2) (x : Point 2) :
    reverseTest u f x = f (plane u x) := rfl

theorem reflected_twice (u : ℝ) : Function.Involutive (reflect u) := by
  intro ω
  apply ContinuousLinearMap.ext
  intro f
  change ω (reverseTest u (reverseTest u f)) = _
  exact congrArg ω (SchwartzMap.ext fun x => by
    rw [reflected_apply,reflected_apply,inverse_plane u x])

theorem reflected_law (hμ : Stress.ConformalLaw μ Δ) (u : ℝ) :
    MeasurePreserving (reflect u) μ.toMeasure μ.toMeasure :=
  (rotation_preserving hμ flip).comp (Annulus.move_preserving hμ _)

theorem reflected_info (r : Spacing) :
    @Measurable Φ Φ (Magnetic.info (beyond 0 r.val)) (Magnetic.info (region r))
      (reflect r.val) := by
  unfold Magnetic.info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace Φ := Magnetic.info (beyond 0 r.val)
  refine Measurable.of_eval fun f => ?_
  exact Magnetic.evaluate (f := reverseTest r.val f.val)
    (f.property.1.comp_homeomorph (plane r.val))
    (fun y hy => plane_remote r y (f.property.2 (tsupport_comp_subset_preimage ⇑f.val
      (plane r.val).continuous hy)))

theorem cylinder_reflect (hy : Exterior.Cylinder U Y) :
    Continuous (fun q : Φ × ℝ => Y (reflect q.2 q.1)) := by
  obtain ⟨s,P,rfl⟩ := hy
  have ho : Continuous offset := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = 2
    · simp only [offset,ite_eq_left hi]
      exact continuous_const.mul continuous_id
    simp only [offset,ite_eq_right hi]
    exact continuous_const
  exact P.continuous.comp (continuous_pi fun i =>
    (test_move (spatial flip i.val.val)).comp (continuous_fst.prodMk (ho.comp continuous_snd)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
