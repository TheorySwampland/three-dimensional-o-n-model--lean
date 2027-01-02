module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Empty
import Mathlib.Tactic.Linarith

/-! The initial product of moving letters is supported in the half-cell window. The common price of each joined graph is covered by the original price of the letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (stack empty price_stack)
open Letter.Period.Magnetic.Recovery.Full (empty_join)
open Acceleration.Support (Carrier Fiber Space tensor tensor_bound unit)
open Translation.Reversal.Monomial (Frozen frozen frozenPrice frozenPrice_pos
  frozen_carrier frozenLift frozenLift_apply)
open scoped Classical

variable {κ : Type} {G : Frame κ} {β χ : Wide} {u v r K L : ℝ}
    {X V : Finset Site} (z : Frozen G v r V)

local notation "v₀" => Translation.Reversal.Monomial.join empty z

set_option maxHeartbeats 950000

theorem frozen_half (hr : 0 < r) (hv : v ≤ r/2) :
    Carrier G (r/2) r V v₀ := by
  rw [Translation.Reversal.Monomial.join,empty_join]
  exact (frozen_carrier hr (by linarith only [hv]) z).enlarge hv le_rfl

theorem joined_price (χ : Wide) : Slot.price G χ.val v₀ ≤ Real.exp χ.val * frozenPrice χ z := by
  rw [Translation.Reversal.Monomial.join,empty_join]
  exact price_stack G χ.nonneg (fun i => (z i).val)

theorem frozen_norm {y : ∀ i : ↥V, Space G v r {i.val}} (hy : ∀ i, ‖y i‖ ≤ L) :
    ‖frozen y‖ ≤ L ^ V.card := by
  let a := fun i : Fin V.card => unit G v r {(V.equivFin.symm i).val}
  let b := fun i : Fin V.card => y (V.equivFin.symm i)
  refine ((tensor a).le_opNorm b).trans ?_
  refine (mul_le_of_le_one_left (prod_nonneg (fun _ _ => norm_nonneg _))
    (tensor_bound a)).trans ?_
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    (prod_le_prod₀ (s := univ) (f := fun i => ‖b i‖) (g := fun _ => L)
      (fun _ _ => norm_nonneg _) (fun i _ => hy (V.equivFin.symm i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
