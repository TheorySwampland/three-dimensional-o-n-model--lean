module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Child
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! In a fixed facet the only displacement of a local input comes
from the different origins of the parent and child. The two pitches
cancel all powers of the long ratio before the translation. -/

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
open Footprint (realize)
variable {v v' : Space} {a r : Spacing} {q : Point 2}

theorem placed_arm (F : Frame κ) (z : Anchor v) (j : ℕ)
    (hr : r.val = ρ.val * F.ratio.val^(j+1)) (ha : a.val = ρ.val * F.ratio.val)
    (w : Flow.Family) :
    realize z r (Slot.arm F j w) = Arm.grow v z a j (realize z ρ w) := by
  have hb : 0 < F.ratio.val := F.ratio.property
  have e : r * Slot.scale F (j+1) = ρ := by
    apply Subtype.ext
    rw [spacing_mul,Slot.scale_val,hr,mul_assoc,mul_inv_cancel₀ (pow_pos hb _).ne',mul_one]
  have d : resize (dial F.ratio (-(j:ℤ))) (z.center,r) = (z.center,a) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change F.ratio.val^(-(j:ℤ))*r.val = a.val
    rw [hr,ha,zpow_neg,zpow_natCast,pow_succ]
    field_simp
  change Graph.single z.pole z.norm (Placement.place z.center r (Slot.arm F j w)) = _
  rw [Slot.arm,Room.place_join,Room.place_ring (z.center,r),d]
  change Graph.single z.pole z.norm (Flow.join (Flow.ring (z.center,a) j)
    (Placement.translate z.center (Slot.shrinkBy r (Slot.shrinkBy (Slot.scale F (j+1)) w)))) = _
  rw [Mark.scale_scale,e,chain]
  rfl

theorem translated_realize (z : Anchor v) (z' : Anchor v') (hp : z'.pole = z.pole)
    (hc : r.val • q + z'.center = z.center) (w : Flow.Family) :
    realize z' r (Placement.translate q w) = realize z r w := by
  change Graph.single z'.pole z'.norm (Placement.place z'.center r (Placement.translate q w)) =
    Graph.single z.pole z.norm (Placement.place z.center r w)
  rw [translated_place,hc]
  apply Graph.code.injective
  exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Subtype.ext (funext fun _ => hp))))

theorem center (hn : 0 < n) (hK : 0 < K) (i : Cell n) (j : Cell (n*b)) :
    (K*(1/(n:ℝ))) • Band.shift K i j + (Anchor.cell i).center = (Anchor.cell j).center := by
  rw [Band.shift,smul_smul,show K*(1/(n:ℝ))*((n:ℝ)/K) = 1 by field_simp,one_smul]
  exact sub_add_cancel (Band.coordinate j) (Band.coordinate i)

theorem parent_face (hb : 0 < b) (x : Cell (n*b)) :
    (Cell.parent hb x).face = x.face := by
  obtain ⟨⟨y,j⟩,rfl⟩ := (Cell.split n b).surjective x
  change (Cell.parent hb (y.child j)).face = _
  rw [Cell.parent_child]
  rfl

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
