module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition
public import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The conformal chart through two unit-separated points

Inversion about the pole is followed by a coordinate reflection
and a translation. The distance formulas are used only off the pole.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Motion

open EuclideanGeometry

variable {x y p : Space}

def fromChart (p z : Space) : Space := p - turn p (inversion 0 1 (z+p))

def toChart (p z : Space) : Space := inversion 0 1 (turn p (p-z)) - p

theorem twice_turn (p z : Space) : turn p (turn p z) = z :=
  Submodule.reflection_reflection _ _

@[simp] theorem from_to (p z : Space) : fromChart p (toChart p z) = z := by
  rw [fromChart,toChart,sub_add_cancel,inversion_inversion _ one_ne_zero,twice_turn,
    sub_sub_cancel]

@[simp] theorem to_from (p z : Space) : toChart p (fromChart p z) = z := by
  rw [toChart,fromChart,sub_sub_cancel,twice_turn,inversion_inversion _ one_ne_zero,
    add_sub_cancel_right]

theorem to_injective (p : Space) : Function.Injective (toChart p) := Function.LeftInverse.injective (from_to p)

theorem from_injective (p : Space) : Function.Injective (fromChart p) := Function.LeftInverse.injective (to_from p)

theorem from_zero (hp : ‖p‖ = 1) : fromChart p 0 = 0 := by
  have he : inversion (0:Space) 1 p = p :=
    inversion_of_mem_sphere (mem_sphere_zero_iff_norm.mpr hp)
  have ht : turn p p = p :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self p)
  rw [fromChart,zero_add,he,ht,sub_self]

@[simp] theorem from_pole (p : Space) : fromChart p (-p) = p := by
  simp [fromChart]

theorem to_ne_zero (hp : ‖p‖ = 1) (hx : x ≠ 0) : toChart p x ≠ 0 := by
  intro he
  exact hx (by rw [← from_to p x,he,from_zero hp])

theorem to_ne_pole (hx : x ≠ p) : toChart p x ≠ -p := by
  intro he
  exact hx (by rw [← from_to p x,he,from_pole])

theorem distance_first (hp : ‖p‖ = 1) (hx : x ≠ -p) :
    ‖fromChart p x‖ = ‖x‖ / ‖x+p‖ := by
  have hn : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  have h' : x+p ≠ 0 := fun h => hx (eq_neg_of_add_eq_zero_left h)
  have h₁ := dist_inversion_inversion h' hn 1
  have ht : p = turn p (inversion (0:Space) 1 p) := by
    have he := from_zero hp
    rwa [fromChart,zero_add,sub_eq_zero] at he
  rw [fromChart,← dist_eq_norm]
  conv_lhs => arg 1; rw [ht]
  rw [(turn p).isometry.dist_eq,dist_comm,h₁,dist_zero_right,
    dist_zero_right,hp,dist_eq_norm,add_sub_cancel_right]
  ring

theorem distance_second (p x : Space) : dist (fromChart p x) p = ‖x+p‖⁻¹ := by
  rw [fromChart,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,(turn p).norm_map,
    ← dist_zero_right,dist_inversion_center,dist_zero_right,one_pow,one_div]

theorem distance (hx : x ≠ -p) (hy : y ≠ -p) :
    dist (fromChart p x) (fromChart p y) = dist x y / (‖x+p‖ * ‖y+p‖) := by
  have hx' : x+p ≠ 0 := fun h => hx (eq_neg_of_add_eq_zero_left h)
  have hy' : y+p ≠ 0 := fun h => hy (eq_neg_of_add_eq_zero_left h)
  rw [fromChart,fromChart,dist_sub_left,(turn p).isometry.dist_eq,dist_inversion_inversion hx' hy',
    dist_zero_right,dist_zero_right,dist_add_right,one_pow,one_div,div_eq_mul_inv,mul_comm]

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
