module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight.Sheet.Basic

/-! Pair each positive leg with a negative one in the full graph.
The conjugated leaves exchange the roles of the two weights. The star
vacuum can be replaced by the mass at the combined vertical coupling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight

open NonGaussian.Bridge
open Replica.Star (Node layers reading star mass_star)
open Collision.Group (total)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

theorem counted_le (v : I → ℝ) (hv : 0 ≤ v) (α β : Bool × I → ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (p n s t : I → ℕ) (h : ∀ i j, sheets p t i ≠ 0 → sheets n s j ≠ 0 →
      response (double g v hv) 1 i j ≤ α i * β j) :
    counted g v p n s t ≤ mass g v * ((total p + total t).factorial : ℝ) *
      (prod (fun i => α (true, i)) p * prod (fun i => β (true, i)) n *
        prod (fun i => β (false, i)) s * prod (fun i => α (false, i)) t) := by
  rw [counted_residual g v hv]
  have hw := weighted (double g v hv) hα hβ (sheets p t) (sheets n s) h
  rw [total_sheets, prod_sheets, prod_sheets] at hw
  apply (mul_le_mul_of_nonneg_left hw (mass_pos g v).le).trans_eq
  ac_rfl

theorem reading_le (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (α β : Node × I → ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (p n s t l k : I → ℕ)
    (h : ∀ i j, layers p t k i ≠ 0 → layers n s l j ≠ 0 →
      response (star g v w hv hw) 1 i j ≤ α i * β j) :
    reading g v w hv hw p n s t l k ≤ mass g (v+w) *
      ((total p + total t + total k).factorial : ℝ) *
      (prod (fun i => α (none, i)) p * prod (fun i => β (none, i)) n *
        prod (fun i => β (some true, i)) s * prod (fun i => α (some true, i)) t *
        prod (fun i => β (some false, i)) l * prod (fun i => α (some false, i)) k) := by
  unfold reading
  have h' := weighted (star g v w hv hw) hα hβ (layers p t k) (layers n s l) h
  rw [total_layers, prod_layers, prod_layers] at h'
  apply (mul_le_mul (mass_star g v w hv hw) h' (Sector.residual_nonneg ..) (mass_pos g _).le).trans_eq
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight
