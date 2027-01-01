module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Observation


/-! Read the contribution of the gap in every lattice cell.
The sum is justified by a single exterior integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Network Network.Flow Module
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {u q v s : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a : Spacing}


namespace Margin

variable (h : Margin F q v u s a) (hu : u < 1/2) (hs : s ≤ 1)
    (η : Wide) (hA : 1 ≤ F.protect) (V : Values n (Mass F q))
    (U : Values n (A → Mass F q)) (d : Letter.Pattern A)

theorem positive_outer (h : Margin F q v u s a) : 0 < u := h.positive.trans (h.inner.trans h.outer)

def stripWindow (i : Site) : Window F q u d.1.card (strip v d.1 i) a :=
  (chamber F h.positive_outer d.1 i).window h hu hs

def cell (i : Site) : Values n (Mass F u) :=
  (h.stripWindow hu hs d i).column η hA (h.inner.trans (h.outer.trans hu)) V
    (fun j => letter U (d.2 (d.1.equivFin.symm j)))

def localPoint (i : Site) (y : strip v d.1 i) : Values n (Mass F u) :=
  (h.stripWindow hu hs d i).atPoint η hA (h.inner.trans (h.outer.trans hu)) V
    (fun j => letter U (d.2 (d.1.equivFin.symm j))) y

variable (t : Values n (Table.Map (Flow.Slot.Local F u))) (P : Dual ℝ (Jet ℂ n))

def gapRead (i : Site) : ℝ := P (read (h.cell hu hs η hA V U d i) t)

theorem read_cell (f : Point 2 → ℝ) (i : Site)
    (he : ∀ y : strip v d.1 i, (a.val^3)⁻¹ *
      P (read (h.localPoint hu hs η hA V U d i y) t) = f y.val) :
    IntegrableOn f (strip v d.1 i) ∧
      h.gapRead hu hs η hA V U d t P i = ∫ y in strip v d.1 i, f y :=
  (h.stripWindow hu hs d i).read_column η hA (h.inner.trans (h.outer.trans hu))
    V (fun j => letter U (d.2 (d.1.equivFin.symm j))) t P f he

theorem gap_sum (f : Point 2 → ℝ) (hf : IntegrableOn f (outside v d.1))
    (he : ∀ i, ∀ y : strip v d.1 i, (a.val^3)⁻¹ *
      P (read (h.localPoint hu hs η hA V U d i y) t) = f y.val) :
    HasSum (h.gapRead hu hs η hA V U d t P) (∫ y in outside v d.1, f y) := by
  have hi := fun i => (h.read_cell hu hs η hA V U d t P f i (he i)).2
  rw [funext hi]
  exact strip_sum (h.outer.trans hu).le hf

end Margin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
