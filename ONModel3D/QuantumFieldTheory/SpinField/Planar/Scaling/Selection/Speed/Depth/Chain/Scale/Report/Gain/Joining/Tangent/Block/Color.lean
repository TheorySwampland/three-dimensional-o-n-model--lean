module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Select
import Mathlib.Tactic.Ring

/-! The bit means carry the signed spin action independently
of the permutation assigned to the remaining letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Block

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

open Selection.Letter.Packet.Field (FiniteReadout)
open Recovery.Letter.Restart.Symmetry (Group3 bits Signed)
open Meet.Restart.Tagged
open UniqueCFT.Report (Law)

variable {A : Type} [Fintype A] {ρ : Group3 →* Equiv.Perm A}
    {P : Reader (A × Tag.Bits)} {X : Fin 2 → Sphere.Row}

theorem color (hP : FiniteReadout (bits ρ) P) (hX : ∀ j, Marks P j (X j))
    (g : Signed (Fin 2)) (j : Fin 2) (ω : Field 2) :
    (X j).apply (Omit.transform (1,g) ω) = g.sign j * (X (g.perm j)).apply ω := by
  rw [← (hX j).2,← (hX (g.perm j)).2,Law.mean,Law.mean,Finset.mul_sum,
    ← Equiv.sum_comp (bits ρ (1,g)).symm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hP.2]
  change _ * Tag.mark j ((Restart.Symmetry.tagged (ρ (1,g)) g).symm a) = _
  rw [Restart.Symmetry.mark]
  ring

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
