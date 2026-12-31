module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Rebase.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Fixed

/-! Read the original finite template with its magnetic unit rebased before the first channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Sensor (D step)
open Stress
variable {m : ℕ} {H : Word A m → Law A} {p : Decoder Index A} {Δ : ℝ}

open Selection.Letter.Packet.Field (probability rebase)
open Selection.Letter.Packet.Sensor (Approaches)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)


def coord (f : RealTest) (hf : ∀ x, 1/2 < ‖x‖ → f x = 0) (j : Fin 2) : Index := by
  have he (x) (hx : 1/2 < ‖x‖) : componentTest (N := 2) j f x = 0 := by
    exact (componentTest_apply (N := 2) j f x).trans (by rw [hf x hx,zero_smul])
  refine ⟨componentTest (N := 2) j f,HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (1/2)) ?_,fun x hx => he x (lt_of_not_ge hx)⟩
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hx (he x h))

variable [Fintype I] (Q : FieldLaw 2) (c : Spacing) (f : I → RealTest)
    (P : (I × Fin 2 → ℝ) → Law A) (hP : ∀ a, Continuous fun x => (P x).mass a)
    (hf : ∀ i x, 1/2 < ‖x‖ → f i x = 0)

def vector : Decoder Index A where
  law x := P fun i => (c.val / Uniqueness.Rank.Radial.Wall.Read.gain Q) * x (coord (f i.1) (hf i.1) i.2)
  measurable a := (hP a).measurable.comp (Measurable.of_eval fun i =>
    measurable_const.mul (measurable_pi_apply (coord (f i.1) (hf i.1) i.2)))

theorem vector_fixed : Fixed (vector Q c f P hP hf) :=
  ⟨I × Fin 2,inferInstance,fun i => coord (f i.1) (hf i.1) i.2,
    fun x => P fun i => (c.val / Uniqueness.Rank.Radial.Wall.Read.gain Q) * x i,fun a =>
      (hP a).comp (continuous_pi fun _ => continuous_const.mul (continuous_apply _)),fun _ => rfl⟩

theorem vector_law (ω : Field 2) :
    (vector Q c f P hP hf).law (values tests ω) =
      (rebase Q c (Meet.Restart.Vector.reader f P hP)).law ω := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
