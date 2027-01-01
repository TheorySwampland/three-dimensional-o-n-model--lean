module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.First

/-! The only separate consistency test concerns an input supported on one cell. All other physical outputs are mixed packets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Atlas Pressure.Geometry Finset Translation.Vacuum
open Spherical.Projection.Registration
open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b : ℕ}
    {A : ℝ} {ha : 0 ≤ A} {u : Finset (Object (Cell (n*b)))}

open Spherical.Projection.Carrier
open Real (exp)
open Acceleration.Scalar

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {c D B : ℝ} {i : Finset (Cell (n*b))}

namespace Stage
variable (w : Stage M E U n b ha c D B)

variable (A₀ : Finset (Cell n) → Submodule ℝ (Common E))

def Packets : Prop :=
  ∀ (t : Finset (Cell n)) z, packet M Cell.center (1/(n:ℝ)) t w.S (w.P t) z ∈ A₀ t

theorem multi (h : w.Packets A₀) (hi : (contact (n*b) A ha).Connected i)
    (hc : i.card ≠ 1) (x : Common E) :
    w.aloneOp i x ∈ A₀ (w.target {.inl i}) := by
  rw [aloneOp,dite_eq_left hi,ite_eq_right hc]
  exact h _ _

theorem grouped (h : w.Packets A₀) (hu : u ∈ source n b A ha)
    (z : ↥u → Common E) :
    assembly w.width w.scale w.positive w.threshold w.room w.S
      (w.P (w.target u)) hu (w.target u) z ∈ A₀ (w.target u) := h _ _

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
