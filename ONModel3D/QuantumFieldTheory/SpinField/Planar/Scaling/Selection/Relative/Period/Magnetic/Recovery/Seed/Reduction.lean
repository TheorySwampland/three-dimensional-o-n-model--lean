module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Packing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Nodes

/-! The physical shrink of a packed configuration is exactly the packing at the smaller grid scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow Set
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}


open Flow.Slot (scale point shrinkBy Room)
open Placement (stack place)
open Initial.Window (shrink reduced shrink_product shrink_point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Cylinder (extent)
open UniqueCFT.Rigidity.Arc (Jet)

theorem shrink_stack (a : Spacing) (w : Fin k → Family) :
    shrinkBy a (stack w) = stack (fun i => shrinkBy a (w i)) := by
  induction k with
  | zero => exact Sigma.ext rfl (heq_of_eq (funext fun i : Fin 0 => i.elim0))
  | succ k ih =>
    rw [stack,Mark.scale_join,ih,stack]

theorem scale_add (F : Network.Flow.Frame κ) (j l : ℕ) :
    (scale F (j+l)).val = (scale F l).val * (scale F j).val := by
  simp only [Flow.Slot.scale_val,pow_add,mul_inv_rev]

variable {A : Type} [Fintype A] {η : Wide} {γ : ℝ} (r : Room F q η γ)
    (U : Values n (A → Mass F q)) (D : Finset Site) (j l : ℕ)
    (hf : (scale F j).val * (extent D + q) ≤ q)

theorem fits_add (hf : (scale F j).val * (extent D + q) ≤ q) (h₀ : 0 ≤ q) :
    (scale F (j+l)).val * (extent D + q) ≤ q := by
  rw [scale_add,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hf (scale F l).property.le).trans
    (mul_le_of_le_one_left h₀ (Flow.Slot.scale_le_one _ _))

variable (h' : (scale F (j+l)).val * (extent D + q) ≤ q)

theorem shrink_square (w : Fin D.card → Flow.Slot.Local F q) :
    reduced r l ((square r.upper D j hf).assemble w) =
      (square r.upper D (j+l) h').assemble w := by
  apply Subtype.ext
  change shrinkBy _ (stack _) = stack _
  rw [shrink_stack]
  refine congrArg stack (funext fun i => ?_)
  let z := embed (D.equivFin.symm i).val
  have he (x : Item) : (Placement.shift ((scale F j).val • z) (x.scale (scale F j))).scale
      (scale F l) = Placement.shift ((scale F (j+l)).val • z) (x.scale (scale F (j+l))) := by
    cases x <;>
      simp only [Placement.shift,Item.scale,Sum.map_inl,Sum.map_inr,scale_add,smul_add,
        smul_smul,mul_assoc]
  exact Sigma.ext rfl (heq_of_eq (funext fun k => he ((w i).val.2 k)))

theorem shrink_product_square (x : Fin D.card → Mass F q) :
    shrink r l ((square r.upper D j hf).product η r.fit.one r.upper x) =
      (square r.upper D (j+l) h').product η r.fit.one r.upper x := by
  let P := square r.upper D j hf
  let Q := square r.upper D (j+l) h'
  have hn : Normal (fun y => shrink r l (P.product η r.fit.one r.upper y)) :=
    fun t Y i => shrink_product r l P t Y i
  refine hn.ext η (product_normal Q η r.fit.one r.upper) (fun w => ?_) x
  change shrink _ _ (P.product _ _ _ (fun i => point η (w i))) =
    Q.product _ _ _ (fun i => point η (w i))
  rw [P.product_point,Q.product_point,shrink_point]
  exact congrArg _ (shrink_square r D j l hf h' w)

theorem shrink_pack (H : (↥D → A) → Jet ℂ n) :
    (fun i => shrink r l (pack η r.fit.one r.upper U D j hf H i)) =
      pack η r.fit.one r.upper U D (j+l) h' H := by
  funext i
  simp only [pack,vector,Local.multiply,map_sum,map_smul,shrink_product_square r D j l hf h']


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
