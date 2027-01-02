module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Vanishing

/-! A smooth homogeneous reading of degree k vanishes above frequency k. At frequency k its single opposite-direction derivative of order k at zero determines the entire reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}

variable {m : ℕ} {p : Point 2} {w : Point 2 → ℂ}

theorem Weight.excess (h : Weight k m w) (hm : k < m) (hp : radius p < 1) : w p = 0 := by
  induction k generalizing m w p with
  | zero =>
    cases m with
    | zero => exact (Nat.lt_irrefl _ hm).elim
    | succ m => exact (h.zero_degree hp).trans h.zero_origin
  | succ k ih =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ hm).elim
    | succ m =>
      exact h.zero_of_step hp
        (fun _ hz => ih h.up (by omega) hz)
        (fun _ hz => ih h.down (by omega) hz)
        (fun _ hz => ih h.perp (by omega) hz)

theorem Weight.highest (h : Weight k k w)
    (hz : jet (axis 0) (-axis 1) k w 0 = 0) (hp : radius p < 1) : w p = 0 := by
  induction k generalizing w p with
  | zero => exact (h.zero_degree hp).trans hz
  | succ k ih =>
    rw [jet_last] at hz
    exact h.zero_of_step hp
      (fun _ he => h.up.excess (by omega) he)
      (fun _ he => ih h.down hz he)
      (fun _ he => h.perp.excess (by omega) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
