module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Mark
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-! The mass of a marked packet is the product of the independent
uniform choices. It sums to one even for the empty packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}


def price (D : Finset (Finset Site)) := (Fintype.card (Mark D) : ℝ)⁻¹

theorem price_nonneg (D : Finset (Finset Site)) : 0 ≤ price D :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

theorem mark_card (D : Finset (Finset Site)) :
    Fintype.card (Mark D) = ∏ X ∈ D, X.card := by
  simp only [Mark,Fintype.card_pi,Fintype.card_coe]
  exact prod_attach D card

theorem price_product (D : Finset (Finset Site)) :
    price D = ∏ X ∈ D, (X.card:ℝ)⁻¹ := by
  rw [price,mark_card,Nat.cast_prod,prod_inv_distrib]

theorem price_union (h : Disjoint D E) : price (D ∪ E) = price D * price E := by
  simp only [price_product,prod_union h]

theorem price_total (h : Packet H D) : ∑ _ : Mark D, price D = 1 := by
  have := possible h
  rw [sum_const,card_univ,nsmul_eq_mul,price,mul_inv_cancel₀ (by positivity)]

theorem price_subsum (h : Packet H D) (s : Finset (Mark D)) :
    ∑ _ ∈ s, price D ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => price_nonneg D)).trans_eq
    (price_total h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
