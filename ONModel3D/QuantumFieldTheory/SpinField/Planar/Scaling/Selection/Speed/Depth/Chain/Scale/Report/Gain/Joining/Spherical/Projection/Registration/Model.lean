module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Cell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Represent each occupied support by normal measures on protected
spherical graphs. The native chart of every item is retained in
the measure space, including at a change of registration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


structure Model (F : Frame κ) where
  guard : ℝ
  radius : ℝ
  cost : ℝ
  mark : ℝ
  loss : ℝ
  spacing : 16*(F.protect*F.period) ≤ guard
  guard_pos : 1 ≤ guard
  radius_pos : 0 < radius
  cost_pos : 0 < cost
  mark_pos : 0 < mark
  loss_pos : 0 < loss

namespace Model

variable (M : Model F)

def Valid (p : I → Atlas.Space) (s : ℝ) (S : Finset I) (g : Graph) : Prop :=
  F.Tuned g.word ∧ g.Protected M.guard F.ratio.val ∧ g.Internal M.guard F.ratio.val ∧
    (∀ i, (g.word.2 i).marks ≠ 0 → QFTInfra.Foundation.radius (g.word.2 i).center ≤ 2) ∧
    ∀ i, ∃ x ∈ S, dist (g.point i) (p x) + M.guard * g.finalScale F.ratio.val i ≤ M.radius*s

abbrev Label (p : I → Atlas.Space) (s : ℝ) (S : Finset I) :=
  {g : Graph // M.Valid p s S g}

abbrev support (p : I → Atlas.Space) (s : ℝ) (S : Finset I) := N (M.Label p s S)

abbrev Space (n : ℕ) (S : Finset (Atlas.Cell n)) :=
  M.support Atlas.Cell.center (1/(n:ℝ)) S

def extent (F : Frame κ) (g : Graph) (s : ℝ) :=
  1 + (g.word.1:ℝ) + count g.word.2 + gapRate F.ratio.val * g.gap s

def price (s : ℝ) (g : Graph) :=
  M.cost^g.word.1 * M.mark^(count g.word.2) * exp (M.loss * extent (F := F) g s)

theorem price_pos (s : ℝ) (g : Graph) : 0 < M.price s g :=
  mul_pos (mul_pos (pow_pos M.cost_pos _) (pow_pos M.mark_pos _)) (exp_pos _)

def atom {p : I → Atlas.Space} {s : ℝ} {S : Finset I} (x : M.Label p s S) :
    M.support p s S := M.price s x.val • N.dirac x

theorem location {p : I → Atlas.Space} {S : Finset I} (x : M.Label p s S)
    (i : Fin x.val.word.1) : ∃ y ∈ S, dist (x.val.point i) (p y) ≤ M.radius*s := by
  obtain ⟨y,hy,h⟩ := x.property.2.2.2.2 i
  exact ⟨y,hy,(le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans M.guard_pos)
    (x.val.final_pos F.ratio_ge i).le)).trans h⟩

end Model

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
