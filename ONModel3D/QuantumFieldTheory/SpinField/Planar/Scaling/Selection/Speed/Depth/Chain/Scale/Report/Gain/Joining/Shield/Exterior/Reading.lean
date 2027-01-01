module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Velocity

/-! The given derivative tables already solve the linear evolution on the space of compatible widths. No convergence radius is used in this comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior

open Finset Network Network.Flow
open Acceleration.Start (damp)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {B : ℝ} {η θ : Wide} {X : Finset Site} (D : Record F W η θ B X)

open Precision.Shuffle (splitAt)

def coefficients (hD : D.Natural) (f : Table.Map W) (m : ℕ) : space D :=
  ⟨fun a => D.jet (D.seed f) m a,fun a b h => D.jet_matches _ hD (D.seed_matches f) m a b
    a.property.1 h b.property.2⟩

theorem coefficients_at (hD : D.Natural) (f : Table.Map W) (m : ℕ) (a : Band η θ) :
    valueAt D a (coefficients D hD f m) = D.evolution (D.seed f) a m := rfl

theorem coefficients_zero (hD : D.Natural) (f : Table.Map W) (a : Band η θ) :
    valueAt D a (coefficients D hD f 0) = D.seed f a := by
  rw [coefficients_at,evolution,jet]

theorem generated (hD : D.Natural) (f : Table.Map W) :
    evolves (step D hD) (coefficients D hD f) := by
  intro n
  apply ext D
  intro a w
  change Table.eval w (valueAt D a (((n+1:ℕ):ℝ) • coefficients D hD f (n+1))) =
    Table.eval w (valueAt D a (splitAt n fun i j => step D hD i (coefficients D hD f j)))
  rw [splitAt,map_smul,map_smul,map_sum,map_sum,smul_eq_mul]
  simp only [Table.eval_apply,step_at,coefficients_at,evolution]
  refine (congrArg (((n+1:ℕ):ℝ) * ·) (D.jet_succ (D.seed f) n a w)).trans ?_
  rw [mul_inv_cancel_left₀ (Nat.cast_pos.mpr (Nat.succ_pos n)).ne']
  refine sum_congr rfl fun i _ => ?_
  exact D.insertRow_eq hD (D.jet_matches _ hD (D.seed_matches f) (n-i)) a a.property.1
    a.property.2 i w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior
end
