module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Vector

/-! Transporting the input reader through the test record commutes with every subsequent uncorrected update. -/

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
variable {Q : FieldLaw 2} {W : Reader A} {K : Channel (width m) A} {c : Spacing}

open Selection.Letter.Packet.Field (rebase_step)

theorem iterate_law (hp : ∀ ω, p.law (values tests ω) = (rebase Q c U).law ω)
    (Δ : ℝ) (hc : Meet.Mixing.Interior K) (k : ℕ) (ω : Field 2) :
    ((channel Δ (Meet.Terminal.rule hc 0))^[k] p).law (values tests ω) =
      (rebase Q c ((step Δ K)^[k] U)).law ω := by
  induction k generalizing ω with
  | zero => exact hp ω
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Selection.Letter.Packet.Field.rebase_law,
      ← rebase_step]
    have hi : Function.Injective (Meet.Terminal.cell hc) := fun _ _ he => Subtype.ext (congrArg (fun d : ↥(box m) => d.val) he)
    refine Eq.trans (Selection.Letter.Packet.Sensor.restrict
      (fun d => ((channel Δ (Meet.Terminal.rule hc 0))^[k] p).law
        (descend Δ m d (values tests ω))) _ hi K.rule) ?_
    refine congrArg (fun w : Law (↥K.cell → A) => w.bind K.rule) (congrArg Law.array ?_)
    exact funext fun d => ih ((D Δ m ω).comp (Reference.translate d.val))

theorem bundle_law (hp : ∀ ω, p.law (values tests ω) = (rebase Q c U).law ω)
    (Δ : ℝ) (hc : Meet.Mixing.Interior K) (k : ℕ) (ω : Field 2) (x : Word A m) :
    ((bundle Δ m ((channel Δ (Meet.Terminal.rule hc 0))^[k] p)).law (values tests ω)).mass x =
      probability (rebase Q c ((step Δ K)^[k] U)) (box m) x (D Δ m ω) :=
  Finset.prod_congr rfl fun d _ => congrArg (fun q : Law A => q.mass (x d))
    (iterate_law hp Δ hc k ((D Δ m ω).comp (Reference.translate d.val)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
