module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sampling
import Mathlib.Tactic.Ring

/-! Evaluate the real Fourier coordinates in the same probability law
as the centering. Products use both relative signs of the two charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (Charge)
open NonGaussian.Dipole (corr corr_inv)
variable (ν : Collision.State)

def cosine (p : Word) : Observable :=
  ⟨fun σ => XY.re (p (fun x => XY.point (σ x))),
    XY.continuous_re.comp ((map_continuous p).comp (continuous_pi fun x =>
      XY.point.continuous.comp (continuous_apply x)))⟩

def reads (X : Observable) (p : Word) : ℝ :=
  ∫ σ, X σ * cosine p σ ∂ν.toMeasure

private theorem integrable_cos (p : Word) : Integrable (cosine p) ν.toMeasure :=
  (cosine p).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem integrable_reads (X : Observable) (p : Word) :
    Integrable (fun σ => X σ * cosine p σ) ν.toMeasure :=
  (X.continuous.mul (cosine p).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem cosine_mul (p q : Word) :
    cosine p * cosine q = (1/2:ℝ) • (cosine (p*q) + cosine (p/q)) := by
  ext σ
  let z := fun x => XY.point (σ x)
  change XY.re (p z) * XY.re (q z) = (1/2:ℝ) * (XY.re ((p*q) z) + XY.re ((p/q) z))
  rw [ContinuousMonoidHom.mul_apply,show (p/q) z = p z / q z from rfl,XY.real_mul,XY.real_div]
  ring

theorem reads_smul (t : ℝ) (X : Observable) : reads ν (t • X) = t • reads ν X := by
  ext p
  simp only [reads,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,
    Pi.smul_apply]

theorem reads_add (X Y : Observable) : reads ν (X + Y) = reads ν X + reads ν Y := by
  ext p
  simp only [reads,ContinuousMap.add_apply,add_mul,Pi.add_apply]
  exact integral_add (integrable_reads ν X p) (integrable_reads ν Y p)

theorem reads_sum {I : Type*} (s : Finset I) (X : I → Observable) :
    reads ν (∑ i ∈ s, X i) = ∑ i ∈ s, reads ν (X i) := by
  ext p
  simp only [reads,ContinuousMap.sum_apply,Finset.sum_mul,Finset.sum_apply]
  exact integral_finsetSum _ fun i _ => integrable_reads ν (X i) p

theorem reads_pair (p : Word) : reads ν (cosine p) = pair ν p := by
  ext q
  change (∫ σ, (cosine p * cosine q) σ ∂ν.toMeasure) = _
  rw [cosine_mul]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.add_apply,integral_const_mul]
  rw [integral_add (integrable_cos ν _) (integrable_cos ν _)]
  change 1/2 * (corr ν (p*q) + corr ν (p/q)) = Compute.pair (corr ν) p q
  rw [Compute.pair]
  ring

theorem reads_center (p : Word) :
    reads ν (center ν (cosine p)) = difference ν p := by
  ext q
  simp only [reads,center,ContinuousMap.sub_apply,ContinuousMap.const_apply,sub_mul]
  rw [integral_sub (integrable_reads ν _ _) ((integrable_cos ν _).const_mul _),
    integral_const_mul]
  exact congrArg (· - corr ν p * corr ν q) (congrFun (reads_pair ν p) q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica
end
