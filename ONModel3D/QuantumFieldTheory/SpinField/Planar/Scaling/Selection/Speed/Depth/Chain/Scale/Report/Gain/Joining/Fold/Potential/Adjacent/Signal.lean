module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Transfer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Use the full sixteenth power of the physical detector signal when controlling the reset curve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

open Actual.Overlap
open Actual.Update.Power (Form extract)
open Actual.Overlap.Neighbor (signal firstRow reset)

variable {n : ℕ} {x : ℕ → X} {ξ : X}

open Actual.Ancestor

theorem diagonal (W : FormalMultilinearSeries ℝ X X) (n : ℕ) :
    Form n (fun a => W n (fun _ => a)) := by
  intro I _ v
  refine ⟨fun w => W n (fun i => v (w i)),fun a => ?_⟩
  refine ((W n).map_sum (α := fun _ => I) (fun _ i => a i • v i)).trans ?_
  exact sum_congr rfl fun w _ => (W n).map_smul_univ (fun i => a (w i)) (fun i => v (w i))

variable [FiniteDimensional ℝ X]

def change (j : ℕ → ℕ) (x : ℕ → X) (ξ : X) (y : ℕ → ℝ) (n s : ℕ) (t : ℝ) :=
  reset y (scan p j (fun a => x a+t • ξ) y n) s

theorem change_zero (j : ℕ → ℕ) (x : ℕ → X) (ξ : X) (y : ℕ → ℝ) (n s : ℕ) :
    change p j x ξ y n s 0 = reset y (scan p j x y n) s := by
  simp only [change,zero_smul,add_zero]

theorem curve (j : ℕ → ℕ) (x : ℕ → X) (ξ : X) (y : ℕ → ℝ) (n s : ℕ) :
    Curve n (change p j x ξ y n s) := by
  unfold change reset scan Coordinate.curve
  refine Curve.scale (Curve.sum (g := fun i : Fin n => fun t => (y s^16)^(i.val+1) •
    reparam p (j s) (i.val+1) (fun _ => x s+t • ξ)) ?_) _
  exact fun i _ => (Curve.line (diagonal _ _) (x s) ξ i.isLt).scale _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
