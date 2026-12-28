module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Gauge

/-! Translation and angular labels transform with opposite signs at
the reflected position. The local frame is retained in each mixed
derivative of the sensor table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix
open Mesh


/-- A translation derivative is odd and an angular derivative is even. -/
def parity (b : Chain.Label) : ℝ := if b.1 = 0 then -1 else 1

structure Reflected (o : Point 2) (d : ℝ) (p q : Chain.Probe) : Prop where
  translation : q.1 = (-d) • p.1
  arm : ∀ z, Chain.arm (mirror o z) q = d • Chain.arm z p

theorem reflected (o x : Point 2) (b : Chain.Label) :
    Reflected o (parity b) (Chain.globalProbe x b) (Chain.globalProbe (mirror o x) b) := by
  constructor
  · by_cases h : b.1 = 0 <;> simp [parity, Chain.globalProbe, Chain.probe, h]
  · intro z
    rw [Chain.arm_globalProbe, Chain.arm_globalProbe, Chain.moment, Chain.moment, mirror_sub]
    by_cases h : b.1 = 0 <;> simp [parity, Chain.probe, h]

variable {o : Point 2} {d e f : ℝ} {p q r P Q R : Chain.Probe}

theorem Reflected.first (hp : Reflected o d p P) (hq : Reflected o e q Q)
    (z : Point 2) (X : Chain.Motion) :
    Chain.first (mirror o z) (pull o X) P Q = -(d * e) * Chain.first z X p q := by
  simp [Chain.first, hp.arm, hq.arm, hp.translation, hq.translation, pull_rotation,
    pull_velocity, dotProduct_smul, smul_dotProduct]
  ring

theorem Reflected.volume (hp : Reflected o d p P) (hq : Reflected o e q Q)
    (hr : Reflected o f r R) :
    Chain.triVolume P Q R = -(d * e * f) * Chain.triVolume p q r := by
  simp [Chain.triVolume, hp.translation, hq.translation, hr.translation, dotProduct_smul,
    smul_dotProduct]
  ring

private theorem polar_sign (u b v : Point 2) (d : ℝ) :
    Chain.polar (-u) (-b) ((-d) • v) = (-d) • Chain.polar u b v := by
  simp only [Chain.polar, neg_dotProduct, dotProduct_neg, dotProduct_smul,
    smul_eq_mul, neg_neg]
  module

theorem Reflected.angular (hp : Reflected o d p P) (hq : Reflected o e q Q)
    (hr : Reflected o f r R) (z u b : Point 2) :
    Chain.angular (mirror o z) (-u) (-b) P Q R = -(d * e * f) * Chain.angular z u b p q r := by
  simp only [Chain.angular, hp.arm, hq.arm, hr.arm, hp.translation, hq.translation,
    hr.translation, polar_sign, map_smul, LinearMap.smul_apply, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

theorem Reflected.axial (hp : Reflected o d p P) (hq : Reflected o e q Q)
    (hr : Reflected o f r R) (z w : Point 2) :
    Chain.axial (mirror o z) (-w) P Q R = -(d * e * f) * Chain.axial z w p q r := by
  simp only [Chain.axial, Chain.vertex, hp.arm, hq.arm, hr.arm, hp.translation, hq.translation,
    hr.translation, dotProduct_smul, smul_dotProduct, dotProduct_neg, smul_eq_mul]
  ring

theorem Reflected.second (hp : Reflected o d p P) (hq : Reflected o e q Q)
    (hr : Reflected o f r R) (x y : Point 2) (X : Chain.Motion) :
    Chain.second (mirror o x) (mirror o y) (pull o X) P Q R =
      -(d * e * f) * Chain.second x y X p q r := by
  simp only [Chain.second, mirror_center, mirror_sub, pull_rotation, pull_velocity, map_neg,
    hp.angular hq hr, hp.axial hq hr, hp.volume hq hr, neg_dotProduct, dotProduct_neg, neg_neg]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end
