module

public import ONModel3D.StatisticalMechanics.Cylinder.Reading.Projection
import Mathlib.Tactic

/-! The affine action on full data records the moving pole before transverse projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading

open Filter
open Direction (column north layerMean)
open Restriction (H)
open Mehler (Label)
open Vacuum (orthogonal)
open scoped Topology Matrix

variable {N L : ℕ+} {S : Finset Label}

def twist (u : GroupO N) (c : ℂ) (p : Pair N) : Pair N :=
  (c.re • orthogonal u p.1 - c.im • orthogonal u p.2,
   c.im • orthogonal u p.1 + c.re • orthogonal u p.2)

def move (u : GroupO N) (d : SpinSpace N) (τ : Momentum → ℂ) (z : Full N S) : Truncation.Space N S :=
  proj (orthogonal u z.1 + d, fun k => ((z.2 k).1, twist u (τ k.val.val.val) (z.2 k).2))

def offset (L : ℕ+) (u : GroupO N) : SpinSpace N :=
  Real.sqrt L.val • ((column u).val - (north N).val)

def φ (u : GroupO N) (y : Square L) (z : Full N S) : Truncation.Space N S :=
  move u (offset L u) (Fock.translation y) z

theorem flatten_twist (g : H N) (c : ℂ) (p : Pair N) :
    flatten (twist g.val c p) =
      Mehler.rotation (Mehler.transverse g) c *ᵥ flatten p := by
  simp only [twist, flatten, cut_sub, cut_add, cut_smul, cut_orthogonal, Mehler.rotation_apply]
  rfl

theorem move_pack (g : H N) (x : Rotor.Field N) (τ : Momentum → ℂ) (z : Full N S) :
    move g.val (Chart.pack (x,0)) τ z = Truncation.forward g x τ (proj z) := by
  refine Prod.ext ?_ (funext fun k => Prod.ext rfl ?_)
  · exact (cut_add _ _).trans (congrArg₂ (· + ·) (cut_orthogonal g z.1) (cut_pack x 0))
  · exact flatten_twist g (τ k.val.val.val) (z.2 k).2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading
end
