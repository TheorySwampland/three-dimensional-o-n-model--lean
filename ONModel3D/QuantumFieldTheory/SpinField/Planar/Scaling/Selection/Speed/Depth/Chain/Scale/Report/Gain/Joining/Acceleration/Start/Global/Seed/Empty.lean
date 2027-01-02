module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Silence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Piece

/-! The projected empty support has no translated contribution, independently of the time parameter. -/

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

variable {L : Cell n → Kernel (Cell n) Unit M n}
    (h : Bound a θ (Fintype.card (Cell n)) B (menu L))
    (g : Rule a θ B L) (hd : Natural a θ (menu L))
    (ha : M.loss ≤ a.val)
    (x : ℕ → N (Surface.State (Cell n) Unit M n)) (α : ℝ)

include g hd

theorem empty_order (l : ℕ) : slice ∅ (h.reverse x α l) = slice ∅ (h.reverse x 0 l) := by
  let h₁ := h.restricted ∅ (g.local_cost h.one ∅)
  have hz (u : Wide) (i : ℕ) (w : W) : restricted ∅ (menu L) u i w = 0 := by
    simp only [restricted,menu_gate L ∅ g.visited,sum_empty,ite_self]
  rw [h.projected ∅ h₁ (g.outside ∅) x α hd l,
    h.projected ∅ h₁ (g.outside ∅) x 0 hd l,h₁.silent hz,h₁.silent hz]

theorem empty_piece (p : Y → N Graph) (hx : Bound.polynomial x)
    (ht : |α| * Bound.rate B a θ < 1) :
    piece ha h α ∅ x p = portionAt ha h 0 ∅ x := by
  rw [piece,dite_eq_right (by simp)]
  have hu (t : ℝ) (ht : |t| * Bound.rate B a θ < 1) :
      HasSum (fun l => strip ha ∅ (h.reverse x t l)) (portionAt ha h t ∅ x) :=
    (h.polynomial_absolute x t hx ht).of_norm.hasSum.mapL _
  refine (hu α ht).unique ((hu 0 (by simp)).congr_fun fun l => ?_)
  simp only [strip,ContinuousLinearMap.comp_apply,empty_order h g hd x α]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
