module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Family

/-! A finite average on each signed color orbit. The formula applies to each atomic term, so the number of input terms can depend on the component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Atom

open Recovery.Letter.Restart.Symmetry (Signed)
open Slot (Local)
open scoped Classical

variable {κ ι : Type} [Fintype ι] {F : Frame κ} {u : ℝ}
    (I : Fin 2 → Atom ι F u) (i : Fin 2)
local notation "G" => Signed (Fin 2)

abbrev Choice := Σ g : G, Fin (I (g.perm i)).n

def multiplier (g : G) (w : Local F u) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * g.sign i * Orbit.polarity g⁻¹ w.val

def rotated (q : Choice I i) : Local F u :=
  Orbit.turn q.1⁻¹ ((I (q.1.perm i)).label q.2)

def coefficient (q : Choice I i) (z : ι → ℝ) : ℝ :=
  multiplier i q.1 ((I (q.1.perm i)).label q.2) * (I (q.1.perm i)).weight q.2 z

def orbit : Atom ι F u where
  n := Fintype.card (Choice I i)
  label j := rotated I i ((Fintype.equivFin _).symm j)
  weight j := coefficient I i ((Fintype.equivFin _).symm j)
  analytic _ := analyticAt_const.mul ((I _).analytic _)

theorem orbit_sum {E : Type} [AddCommMonoid E] (f : Local F u → ((ι → ℝ) → ℝ) → E) :
    (∑ j, f ((orbit I i).label j) ((orbit I i).weight j)) =
      ∑ g : G, ∑ j, f (Orbit.turn g⁻¹ ((I (g.perm i)).label j))
        (fun z => multiplier i g ((I (g.perm i)).label j) * (I (g.perm i)).weight j z) := by
  refine (Equiv.sum_comp (Fintype.equivFin (Choice I i)).symm
    (fun q => f (rotated I i q) (coefficient I i q))).trans ?_
  rw [Fintype.sum_sigma]
  rfl

theorem orbit_input (η : Wide) (z : ι → ℝ) :
    (orbit I i).input η z = ∑ g : G, ∑ j,
      (multiplier i g ((I (g.perm i)).label j) * (I (g.perm i)).weight j z) •
        Slot.point η (Orbit.turn g⁻¹ ((I (g.perm i)).label j)) :=
  orbit_sum I i fun w c => c z • Slot.point η w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Atom
end
