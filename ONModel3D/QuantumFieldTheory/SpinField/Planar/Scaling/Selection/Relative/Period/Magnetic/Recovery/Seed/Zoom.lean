module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Motion

/-! Composing the two apertures acts exactly on the local masses, including the price compensation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}


open Flow.Slot (scale Room point shrinkBy)
open Initial.Window (shrink reduced shrink_product shrink_point)
open Placement (stack)

variable {η : Wide} {γ : ℝ} (r : Room F q η γ) (j l : ℕ)
    {x : Point 2} (hx : ‖x‖ + (scale F j).val*q ≤ q)

include hx in
theorem fits_slide (h₀ : 0 ≤ q) :
    ‖(scale F l).val • x‖ + (scale F (j+l)).val*q ≤ q := by
  rw [norm_smul_of_nonneg (scale F l).property.le,scale_add,mul_assoc,← mul_add]
  exact (mul_le_mul_of_nonneg_left hx (scale F l).property.le).trans
    (mul_le_of_le_one_left h₀ (Flow.Slot.scale_le_one _ _))

theorem slide_atom (h₀ : 0 ≤ q) (w : Fin 1 → Flow.Slot.Local F q) :
    reduced r l ((offsetBox j hx).assemble w) =
      (offsetBox (j+l) (fits_slide j l hx h₀)).assemble w := by
  apply Subtype.ext
  change shrinkBy _ (stack _) = stack _
  rw [shrink_stack]
  refine congrArg stack (funext fun i => ?_)
  have he (y : Item) : (Placement.shift x (y.scale (scale F j))).scale (scale F l) =
      Placement.shift ((scale F l).val • x) (y.scale (scale F (j+l))) := by
    cases y <;> simp only [Placement.shift,Item.scale,Sum.map_inl,Sum.map_inr,
      scale_add,smul_add,smul_smul,mul_assoc]
  exact Sigma.ext rfl (heq_of_eq (funext fun k => he ((w i).val.2 k)))

theorem slide_shrink (h₀ : 0 ≤ q) (V : Values n (Mass F q)) :
    shrinkJet r l (mobile r j hx V) =
      mobile r (j+l) (fits_slide j l hx h₀) V := by
  let P := offsetBox j hx
  let Q := offsetBox (j+l) (fits_slide j l hx h₀)
  have hn : Normal (fun y => shrink r l (P.product η r.fit.one r.upper y)) :=
    fun t Y i => shrink_product r l P t Y i
  funext i
  refine hn.ext η (product_normal Q η r.fit.one r.upper) (fun w => ?_) (fun _ => V i)
  change shrink _ _ (P.product _ _ _ (fun j => point η (w j))) =
    Q.product _ _ _ (fun j => point η (w j))
  rw [P.product_point,Q.product_point,shrink_point]
  exact congrArg _ (slide_atom r j l hx h₀ w)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
