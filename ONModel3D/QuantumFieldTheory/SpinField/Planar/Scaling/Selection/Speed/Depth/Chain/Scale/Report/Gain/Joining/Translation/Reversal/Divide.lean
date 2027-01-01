module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Product

/-! Invert the triangular support convolution using the complete local scalar partition on its diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

variable {K E : Type} [_root_.Field K] [AddCommGroup E] [Module K E]
    {t : K} {a : Finset Site → K} {f : Finset Site → E} {X Y U : Finset Site}

def divide (t : K) (a : Finset Site → K) (f : Finset Site → E) (X : Finset Site) : E :=
  (pressure t a X)⁻¹ • (f X -
    ∑ Y ∈ X.ssubsets.attach, marginal t a X Y.val • divide t a f Y.val)
termination_by X.card
decreasing_by exact card_lt_card (mem_ssubsets.mp Y.property)

theorem recurrence (t : K) (a : Finset Site → K) (f : Finset Site → E) (X : Finset Site) :
    divide t a f X = (pressure t a X)⁻¹ •
      (f X - ∑ Y ∈ X.ssubsets, marginal t a X Y • divide t a f Y) := by
  rw [divide,sum_attach X.ssubsets (fun Y => marginal t a X Y • divide t a f Y)]

theorem recover (h : pressure t a X ≠ 0) (f : Finset Site → E) :
    convolution t a (divide t a f) X = f X := by
  let b (Y : Finset Site) := marginal t a X Y • divide t a f Y
  have he : b X = f X - ∑ Y ∈ X.ssubsets, b Y := by
    change marginal t a X X • divide t a f X = _
    rw [diagonal,recurrence,smul_inv_smul₀ h]
  change ∑ Y ∈ X.powerset, b Y = f X
  rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.rfl : X ⊆ X)),he]
  exact sub_add_cancel _ _

def Regular (t : K) (a : Finset Site → K) (U : Finset Site) :=
  ∀ X ⊆ U, pressure t a X ≠ 0

theorem normalized (h : Regular t a U) (f : Finset Site → E) :
    evaluate t f U = pressure t a U • evaluate t (divide t a f) U := by
  rw [product_evaluate,evaluate,evaluate]
  exact sum_congr rfl fun X hx => by rw [recover (h X (mem_powerset.mp hx))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
