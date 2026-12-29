module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Geometry
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor

/-! A transverse spin sum in the Haar description of the finite box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Spin

open NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open StatisticalMechanics.LeeYang StatisticalMechanics.Stiffness
open FixedCenter.Large.Plane (im_point re_point integral_points)
open Stress.Fixed.Construction.WallGate Stress.Fixed.Gap

variable {V : Type} [Fintype V]

def probe (f : V → ℝ) : Pressure.Reading V :=
  fun z => ∑ i, f i * XY.im (z i)

theorem continuous_probe (f : V → ℝ) : Continuous (probe f) :=
  continuous_finsetSum _ fun i _ => (XY.continuous_im.comp (continuous_apply i)).const_mul _

theorem supported_probe {S : Finset V} {f : V → ℝ} (h : ∀ i ∉ S, f i = 0) :
    Pressure.Supported S (probe f) := by
  intro z v hz
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [hz i hi]
  · simp [h i hi]

theorem zero {W : Pressure.Reading V} {f : V → ℝ} (h : Pressure.Ferro W) :
    Twist.average W (probe f) = 0 := by
  have hp (z : V → Circle) : probe f z⁻¹ = -probe f z := by
    simp [probe, XY.im, ← Finset.sum_neg_distrib, mul_neg]
  have hi := integral_inv_eq_self (fun z => probe f z * W z) (XY.product V)
  simp only [h.even _, hp, neg_mul, integral_neg] at hi
  rw [Twist.average, neg_eq_self.mp hi, zero_div]

variable {Ω : Finset Site}

private theorem mean_points {H : Pattern 2 Ω → ℝ} {W : Pressure.Reading ↥Ω}
    (hw : ∀ η : Pattern 2 Ω, W (XY.points ↥Ω η) = Real.exp (H η))
    (f g : ↥Ω → ℝ) :
    Twist.average W (probe f * probe g) =
      mean H (fun σ => projection f 1 σ * projection g 1 σ) := by
  have hp (q : ↥Ω → ℝ) (η : Pattern 2 Ω) :
      probe q (XY.points ↥Ω η) = projection q 1 η :=
    Finset.sum_congr rfl fun i _ => congrArg (q i * ·) (im_point (η i))
  rw [Twist.average, mean, LeeYang.partition, integral_points, integral_points]
  simp only [Pi.mul_apply, hp, hw]

theorem pair (o : ↥Ω) (a : Site → ℝ) (f g : ↥Ω → ℝ) :
    Probe.Box.pair (fun i : ↥Ω => a i.val) f g =
      Twist.average (induced betaChi o Ω * Pressure.field a) (probe f * probe g) := by
  symm
  apply mean_points
  intro η
  rw [Current.Twist.weight_action]
  change induced betaChi o Ω (XY.points ↥Ω η) * Pressure.field a (XY.points ↥Ω η) = _
  rw [induced_weight betaChi o (Finset.Subset.refl Ω)]
  refine congrArg₂ (· * ·) rfl (congrArg Real.exp ?_)
  exact Finset.sum_congr rfl fun i _ => congrArg (a i.val * ·) (re_point (η i))

theorem average_graph {E : Type} [Fintype E] (u v : E → ↥Ω) (J : E → ℝ) (a : Site → ℝ)
    (f g : ↥Ω → ℝ) :
    Twist.average (Twist.graphWeight u v J * Pressure.field a) (probe f * probe g) =
      mean (Slab.act (N := 2) 0 u v J fun i => a i.val)
        (fun σ => projection f 1 σ * projection g 1 σ) := by
  apply mean_points
  intro η
  simp only [Pi.mul_apply, Slab.act, Twist.graphWeight, Pressure.field, ← Real.exp_add]
  refine congrArg Real.exp (congrArg₂ (· + ·) ?_ ?_)
  · exact Finset.sum_congr rfl fun e _ =>
      congrArg (J e * ·) (XY.inner_eq (η (u e)) (η (v e))).symm
  · exact Finset.sum_congr rfl fun i _ => congrArg (a i.val * ·) (re_point (η i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Spin
end
