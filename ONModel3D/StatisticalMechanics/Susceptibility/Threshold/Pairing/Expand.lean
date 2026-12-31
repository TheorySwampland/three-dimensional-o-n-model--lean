module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Limit
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Mesh
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Reading

/-! Return from the close-pair magnetic unit to the observation unit.
The first-order test takes the difference about one lattice site. Both
linear functionals retain the same scalar and both spin coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open Direction Synchronous PhaseDiagram
open Determinant (Frame)
open Line (moveBy moveBy_apply)
open Decay.Tensor (corner)
open Decay.Chain (node)

def factor (ν : Law) (s : ℕ) (α r : ℝ) (o : Bool) : ℝ :=
  (if o then r⁻¹ else 1) * (unit ν s / α)

variable {ν : Law} {x z v : Point} {s N : ℕ} {d : Fin 3}
    {F : Frame} {X : Reading} {r : ℝ}

/-- Reflection uses one rounded positive offset even at a cell boundary. -/
theorem locations (hN : 1 ≤ N) (hs : F.site = corner N) (hr : 0 ≤ r)
    (x : Point) (d : Fin 3) :
    F.site (x + node N (r • axis d)) = F.site x + Pi.single d (⌊r * N⌋₊:ℤ) ∧
    F.site (x - node N (r • axis d)) = F.site x - Pi.single d (⌊r * N⌋₊:ℤ) := by
  rw [Int.natCast_floor_eq_floor (mul_nonneg hr (Nat.cast_nonneg _))]
  exact signed_sites hN hs x r d

private theorem translate_leg (hu : 0 < unit ν s) {y : Point} {u : Site}
    (hy : F.site y = F.site x + u) (k : Fin 2) :
    (unit ν s / F.a) • moveBy (F.site x) (leg ν s u k) = magnetic F y k := by
  ext σ
  simp only [ContinuousMap.smul_apply, smul_eq_mul, moveBy_apply, leg_apply, shift,
    magnetic, ContinuousMap.coe_mk, hy]
  field_simp

private theorem scale_arm (hu : 0 < unit ν s) (hx : F.X x = moveBy (F.site x) X)
    (hp : F.site (x+v) = F.site x + Pi.single d (s:ℤ))
    (hn : F.site (x-v) = F.site x - Pi.single d (s:ℤ)) (a c r : ℝ) (o : Bool) (k : Fin 2) :
    factor ν s F.a r o • moveBy (F.site x) (arm ν (a⁻¹ • X) d s o c k) =
      (a⁻¹ • F.X x - c • (1 : Reading)) *
        (if o then (2*r)⁻¹ • (magnetic F (x+v) k - magnetic F (x-v) k)
          else magnetic F (x+v) k) := by
  rw [sub_eq_add_neg (F.site x)] at hn
  rw [← translate_leg hu hp, ← translate_leg hu hn, hx]
  cases o <;> ext σ <;>
    simp only [factor, moveBy_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
      ContinuousMap.sub_apply, ContinuousMap.one_apply, arm_apply, leg_apply, smul_eq_mul,
      Bool.false_eq_true, ite_true, ite_false, mul_inv] <;> ring

theorem expand (hu : 0 < unit ν s) (hx : F.X x = moveBy (F.site x) X)
    (hp : F.site (x+v) = F.site x + Pi.single d (s:ℤ))
    (hn : F.site (x-v) = F.site x - Pi.single d (s:ℤ))
    (L : Reading →ₗ[ℝ] ℝ) (z : Point) (a c r : ℝ) (o : Bool) :
    factor ν s F.a r o * ∑ k, L
      (moveBy (F.site x) (arm ν (a⁻¹ • X) d s o c k) * magnetic F z k) =
      remainder o (fun u w => L (F.W u w)) (fun y u w => L (F.X y * F.W u w)) x z v r a c := by
  rw [← smul_eq_mul, ← map_sum, ← map_smul, Finset.smul_sum]
  simp_rw [← smul_mul_assoc, scale_arm hu hx hp hn]
  cases o <;>
    simp only [remainder, Direction.residual, Bool.false_eq_true, ite_true, ite_false, mul_assoc,
      smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.mul_sum,
      magnetic_sum, one_mul, map_sub, map_smul, smul_eq_mul, div_eq_mul_inv, mul_inv] <;> ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
end
