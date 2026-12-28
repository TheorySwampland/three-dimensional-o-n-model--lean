module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Jet
import Mathlib.Tactic.Module

/-! The special conformal generator on an antipodal pair is a
reflected translation multiplied by the square of the radius. On a
great circle the reflection has twice the angular frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P K : Fin 3 → Point 2 → E} {r : ℝ} {a b : Fin 3}

def Lowering (P K : Fin 3 → Point 2 → E) (r : ℝ) : Prop :=
  ∀ (i : Fin 3) (x : Point 2), radius x = 1 →
    K i x = r ^ 2 • ((2 * x i) • (∑ j, x j • P j x) - P i x)

theorem Lowering.north (hl : Lowering P K r) :
    K 0 (e 0) = r ^ 2 • P 0 (e 0) := by
  rw [hl 0 _ (radius_e 0)]
  simp [e, axis, Pi.single_apply, ite_smul]
  module

theorem Lowering.side (hl : Lowering P K r) (ha : 0 ≠ a) :
    K a (e 0) = r ^ 2 • (-P a (e 0)) := by
  rw [hl a _ (radius_e 0)]
  simp [e, axis, ha.symm]

private theorem arc_sum (V : Fin 3 → E) (a : Fin 3) (t : ℝ) :
    (∑ j, arc (e 0) (e a) t j • V j) = cos t • V 0 + sin t • V a := by
  simp [arc, e, axis, Pi.single_apply, add_smul, Finset.sum_add_distrib, ite_smul]

theorem Lowering.arc_north (hl : Lowering P K r) (ha : 0 ≠ a) :
    K 0 ∘ arc (e 0) (e a) = fun t => r ^ 2 •
      (cos (2 * t) • (P 0 ∘ arc (e 0) (e a)) t + sin (2 * t) • (P a ∘ arc (e 0) (e a)) t) := by
  funext t
  have he : arc (e 0) (e a) t 0 = cos t := by simp [arc, e, axis, ha]
  simp only [Function.comp_apply, hl 0 _ ((pair_e ha).rotated t).left, he,
    arc_sum (fun j => P j (arc (e 0) (e a) t)) a t, cos_two_mul, sin_two_mul]
  module

theorem Lowering.arc_side (hl : Lowering P K r) (ha : 0 ≠ a) :
    K a ∘ arc (e 0) (e a) = fun t => r ^ 2 •
      (sin (2 * t) • (P 0 ∘ arc (e 0) (e a)) t - cos (2 * t) • (P a ∘ arc (e 0) (e a)) t) := by
  funext t
  have he : arc (e 0) (e a) t a = sin t := by simp [arc, e, axis, ha.symm]
  simp only [Function.comp_apply, hl a _ ((pair_e ha).rotated t).left, he,
    arc_sum (fun j => P j (arc (e 0) (e a) t)) a t, cos_two_mul_eq_one_sub, sin_two_mul]
  module

theorem Lowering.arc_perp (hl : Lowering P K r) (ha : 0 ≠ a) (hb : 0 ≠ b) (hab : a ≠ b) :
    K b ∘ arc (e 0) (e a) = fun t => (-r ^ 2) • (P b ∘ arc (e 0) (e a)) t := by
  funext t
  have he : arc (e 0) (e a) t b = 0 := by simp [arc, e, axis, hb.symm, hab.symm]
  simp only [Function.comp_apply, hl b _ ((pair_e ha).rotated t).left, he,
    mul_zero, zero_smul, zero_sub, neg_smul, smul_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
