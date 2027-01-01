module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Telescope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Packing

/-! Match a packed central event and its exterior letters with the canonical cylinder frame, including a translated center. -/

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


open Stress.Fixed.Construction.Mesh.Root (embed)
open Initial.Place (compose)
open Flow.Slot (scale)
open Cylinder (extent)

def resize (a c : Spacing) : Sphere := (0,⟨c.val / a.val,div_pos c.property a.property⟩)

theorem resize_frame (a c : Spacing) (x : Point 2) :
    compose (resize a c) (a.val • x,a) = (c.val • x,c) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change 0 + (c.val/a.val) • (a.val • x) = _
    rw [zero_add,smul_smul,div_mul_cancel₀ _ a.property.ne']
  · exact div_mul_cancel₀ _ a.property.ne'

variable {D E : Finset Site} {y : Site}
    (h : Disjoint E (StatisticalMechanics.move y D)) (e : Fin k ≃ ↥E)
    (P : Layout F q q (k+1)) (j : ℕ) (hf : (scale F j).val * (extent D + q) ≤ q)
    (h₀ : 0 < q) (hq : q < 1/2)

theorem grid_alignment
    (hP : P.center 0 = (P.scale 0 * scale F j).val • embed y)
    (hc : ∀ i, P.center i.succ = (P.scale 0 * scale F j).val • embed (e i).val)
    (hs : ∀ i : Fin k, P.scale i.succ = P.scale 0 * scale F j) :
    AlignHead (D := D) (order h e) P (square hq D j hf)
      (Cylinder.layout F (E ∪ StatisticalMechanics.move y D) h₀ hq)
      (resize (P.scale 0 * scale F j) (Cylinder.unit F (E ∪ StatisticalMechanics.move y D) h₀)) := by
  let a := P.scale 0 * scale F j
  let c := Cylinder.unit F (E ∪ StatisticalMechanics.move y D) h₀
  constructor
  · intro i
    change compose (resize a c) (P.center 0 + (P.scale 0).val •
      ((scale F j).val • embed (D.equivFin.symm i).val),a) =
      (c.val • embed (loc h e 0 i).val,c)
    rw [hP,smul_smul,loc_zero,parts_left,map_add,smul_add]
    exact resize_frame a c (embed y + embed (D.equivFin.symm i).val) |>
      (fun he => by simpa only [smul_add] using! he)
  intro i
  change compose (resize a c) (P.center i.succ,P.scale i.succ) =
    (c.val • embed (loc h e i.succ (0 : Fin 1)).val,c)
  rw [hc,hs,loc_succ,parts_right]
  exact resize_frame a c _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
