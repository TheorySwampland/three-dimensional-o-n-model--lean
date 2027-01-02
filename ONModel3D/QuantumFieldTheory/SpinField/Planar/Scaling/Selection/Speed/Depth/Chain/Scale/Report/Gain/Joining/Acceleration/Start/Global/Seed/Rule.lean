module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Surface

/-! Record precisely the occupied cells of the spherical response, even when an occupied input contributes only a scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a θ : Wide} {B α : ℝ}
local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "L₀" => Kernel (Cell n) Unit M n
local notation "σ" => 1/(n:ℝ)
local notation "used" => (fun w : W => Finset.card (Activation.Label.seen (Prod.fst w)))

def Located (w : W) := M.Valid Cell.center σ w.1.seen w.2.val

structure Rule (a θ : Wide) (B : ℝ) (L : Cell n → Kernel (Cell n) Unit M n) : Prop where
  charged : ∀ u : Wide, a.val ≤ u.val → u.val ≤ θ.val → ∀ i w (A : Finset Y),
    ∑ p ∈ A, ‖L p u i w‖ ≤ (A.card + mass w) * B^(i+1)
  visited : ∀ p u i w, ∀ f : Table.Map W,
    (∀ v, v.1.seen = insert p w.1.seen → f v = 0) → N.eval _ (L p u i w) f = 0
  placed : ∀ p u i w, Located w → ∀ f : Table.Map W,
    (∀ v, Located v → f v = 0) → N.eval _ (L p u i w) f = 0

variable {L : Cell n → Kernel (Cell n) Unit M n} (g : Rule a θ B L)

include g

theorem Rule.local_cost (hB : 1 ≤ B) (A : Finset Y) (u : Wide)
    (hl : a.val ≤ u.val) (hu : u.val ≤ θ.val) (i : ℕ) (w : W) :
    ‖gate A (menu L u i w)‖ ≤ (A.card + mass w) * B^(i+1) :=
  menu_cost L A g.visited g.charged hB u hl hu i w

theorem Rule.outside (A : Finset Y) (u : Wide) (i : ℕ) (w : W)
    (hw : ¬w.1.seen ⊆ A) : gate A (menu L u i w) = 0 := by
  rw [menu_gate L A g.visited,ite_eq_right hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
