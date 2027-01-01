module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Bonds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Empty

/-! Identify the native chart of an arm with the chart of the local
word. A whole nonempty chain occupies the first slot in both
representations, including when the input word is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Finset Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell Space)
open MarkStep.Top (Bonds)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u s τ : ℝ} {ρ t : Spacing} {w y : Flow.Family} {n m b : ℕ}

open Letter.Period.Magnetic
variable {v : Space}

private theorem recast {k l : ℕ} (h : k = l) (f : Fin l → Item) :
    (⟨k,f ∘ Fin.cast h⟩ : Flow.Family) = ⟨l,f⟩ := by
  subst k
  rfl

private theorem attach (a : Item) (w : Flow.Family) :
    Flow.join ⟨1,fun _ => a⟩ w = ⟨w.1+1,Arm.prepend a w.2⟩ := by
  change (⟨1+w.1,Fin.append (fun _ : Fin 1 => a) w.2⟩ : Flow.Family) = _
  rw [Fin.append_left_eq_cons]
  exact recast (Nat.add_comm 1 w.1) _

theorem chain (z : Anchor v) (a : Spacing) (j : ℕ) (w : Flow.Family) :
    Graph.single z.pole z.norm (Flow.join (Flow.ring (z.center,a) j) w) =
      Arm.grow v z a j (Graph.single z.pole z.norm w) := by
  cases j with
  | zero =>
    change Graph.single z.pole z.norm (Flow.join Flow.vacant w) = _
    rw [Joint.Density.Annulus.vacant_join]
  | succ j =>
    rw [Flow.ring,attach]
    have he : (fun _ : Fin (w.1+1) => z.pole) =
        Arm.prepend z.pole (fun _ : Fin w.1 => z.pole) := by
      funext i
      cases i using Fin.cases with
      | zero => exact (Arm.cons_zero ..).symm
      | succ i => rw [Arm.cons_succ]
    apply Graph.code.injective
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Subtype.ext he)))

theorem translated_place (z q : Point 2) (a : Spacing) (w : Flow.Family) :
    Placement.place z a (Placement.translate q w) = Placement.place (a.val • q + z) a w := by
  apply congrArg (Sigma.mk w.1)
  funext i
  change Placement.shift z (Item.scale a (Placement.shift q (w.2 i))) =
    Placement.shift (a.val • q + z) (Item.scale a (w.2 i))
  cases w.2 i with
  | inl x => exact congrArg Sum.inl (Prod.ext (by
      change a.val • (x.1+q)+z = a.val • x.1+(a.val • q+z)
      rw [smul_add,add_assoc]) rfl)
  | inr x => exact congrArg Sum.inr (Prod.ext (by
      change a.val • (x.1+q)+z = a.val • x.1+(a.val • q+z)
      rw [smul_add,add_assoc]) rfl)

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
