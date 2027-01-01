module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm

/-! Pack one finite letter event into a prescribed small copy of the standard local cube. -/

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


open UniqueCFT.Rigidity.Arc (Jet)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Flow.Slot (scale scale_le_one scale_lattice)
open Cylinder (extent norm_le_extent separated)

variable {A : Type} [Fintype A] (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (U : Values n (A → Mass F q)) (D : Finset Site) (j : ℕ)
    (hf : (scale F j).val * (extent D + q) ≤ q)

include hq hf in
def square : Layout F q q D.card where
  center i := (scale F j).val • embed (D.equivFin.symm i).val
  scale _ := scale F j
  small _ := scale_le_one F j
  period _ := ⟨_,scale_lattice F j⟩
  inside i := by
    rw [norm_smul_of_nonneg (scale F j).property.le,← mul_add]
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (norm_le_extent _ _) le_rfl) (scale F j).property.le).trans hf
  apart i l hil := by
    have hne : (D.equivFin.symm i).val ≠ (D.equivFin.symm l).val :=
      fun e => hil (D.equivFin.symm.injective (Subtype.ext e))
    rw [← smul_sub,norm_smul_of_nonneg (scale F j).property.le,← mul_add]
    exact mul_le_mul_of_nonneg_left ((show q+q ≤ 1 by linarith).trans (separated hne))
      (scale F j).property.le

def pack (H : (↥D → A) → Jet ℂ n) : Values n (Mass F q) :=
  vector H (fun t => Local.multiply n ((square hq D j hf).product η hA hq)
    (fun i => Local.letter U (t (D.equivFin.symm i))))

theorem pair_pack (H : (↥D → A) → Jet ℂ n) (T : Values n (Mass F q →L[ℝ] ℝ)) :
    pair T (pack η hA hq U D j hf H) =
      ∑ t, H t * pair T (Local.multiply n ((square hq D j hf).product η hA hq)
        (fun i => Local.letter U (t (D.equivFin.symm i)))) :=
  pair_vector _ _ _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
