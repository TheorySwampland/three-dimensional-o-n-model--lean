module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Sensor
import Mathlib.Tactic.Positivity

/-! A fixed descendant has the same magnetic law as its parent. The deterministic coordinate change uses the uncorrected channel scale. -/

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

variable {B : Type} [Fintype B] {Y : Reader B} {μ : FieldLaw 2} {V : Set (Point 2)}
    {n k N : ℕ} {Z : Finset Site} {y : Site} {a : Decoder Index A}
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band.Tree (offset child)

def zoom (Δ : ℝ) (m : ℕ) : ℕ → Site → Field 2 → Field 2
  | 0, _ => id
  | n+1, y => Meet.Restart.shift (offset m y).val ∘ D Δ m ∘ zoom Δ m n (Block.index 0 m y)

theorem zoom_preserves (hc : Stress.ConformalLaw μ Δ) (m n : ℕ) (y : Site) :
    MeasurePreserving (zoom Δ m n y) μ.toMeasure μ.toMeasure := by
  induction n generalizing y with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
    rw [zoom]
    exact (Meet.Restart.preserving hc _).comp
      ((Selection.Letter.Packet.Sensor.preserving hc m).comp (ih _))

theorem tree_values (Δ : ℝ) (m n : ℕ) (y : Site) (ω : Field 2) :
    tree Δ m (values tests ω) n y = values tests (zoom Δ m n y ω) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [tree,ih,descend_values]
    rfl

def view (Δ : ℝ) (m n : ℕ) (y : Site) (a : Decoder Index A) : Decoder Index A where
  law x := a.law (tree Δ m x n y)
  measurable b := (a.measurable b).comp (tree_measurable Δ m n y)

theorem Fixed.view (h : Fixed a) (Δ : ℝ) (m n : ℕ) (y : Site) :
    Fixed (Placement.view Δ m n y a) := by
  obtain ⟨J,t,u,f,hf,he⟩ := h
  refine ⟨J,t,address m n y ∘ u,fun z => f (fun j => factor Δ m ^ n * z j),fun b =>
    (hf b).comp (continuous_pi fun _ => continuous_const.mul (continuous_apply _)),fun x => ?_⟩
  exact (he (tree Δ m x n y)).trans (congrArg f (funext fun j => tree_address Δ m x n y (u j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
