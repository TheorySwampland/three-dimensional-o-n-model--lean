module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Definition
import ONModel3D.StatisticalMechanics.Cylinder.Sign.Integral

/-! The real-field law and the finite symmetric interaction have
identical weights, with each unoriented edge counted once. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail

open MeasureTheory Stiffness.Mark Direction

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

theorem action_eq (N : ℕ+) (β h : ℝ) (p : Site →+ T) :
    spinAction (High.J β p) (fun _ => h • (north N).val) = Sign.action (N := N) β p h :=
  funext fun σ => High.spins_eq β h p σ

theorem mean_eq (N : ℕ+) (β h : ℝ) (p : Site →+ T) (F : (T → Spin N) → ℝ) :
    LeeYang.mean (spinAction (High.J β p) (fun _ => h • (north N).val)) F =
      ∫ σ, F σ ∂Ghost.law N β p h := by
  rw [action_eq]
  exact (Sign.integral_action_eq β p h F).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail
