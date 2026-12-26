module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Haar
public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Operator

/-! Polynomial probability kernels on the stabilizer of the first
axis, and the corresponding averages in an arbitrary internal type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing

open Restriction Character MeasureTheory Finset

variable {N d : ℕ+} {R : Action N d} {κ : H N → ℝ}

def raw (h : H N) : ℝ := N.val + Matrix.trace h.val.val

def kernel (N : ℕ+) (n : ℕ) (h : H N) : ℝ :=
  (∫ g : H N, raw g ^ n ∂haar (H N))⁻¹ * raw h ^ n

def average (κ : H N → ℝ) (R : Action N d) : Module.End ℂ (Carrier d) :=
  (∫ h : H N, (κ h : ℂ) • Rotor.act R h.val ∂haar (H N)).toLinearMap

theorem continuous_raw (N : ℕ+) : Continuous (raw (N := N)) :=
  continuous_const.add (continuous_finsetSum univ fun i _ =>
    (Degree.continuous_coordinate i i).comp continuous_subtypeVal)

theorem continuous_kernel (N : ℕ+) (n : ℕ) : Continuous (kernel N n) :=
  continuous_const.mul ((continuous_raw N).pow n)

theorem average_apply (hκ : Continuous κ) (hR : IsType R) (v : Carrier d) :
    average κ R v = ∫ h : H N, (κ h : ℂ) • R h.val v ∂haar (H N) := by
  have hc : Continuous (fun h : H N => (κ h : ℂ) • Rotor.act R h.val) :=
    (Complex.continuous_ofReal.comp hκ).smul ((Rotor.continuous_act hR).comp continuous_subtypeVal)
  exact ContinuousLinearMap.integral_apply
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) v

theorem raw_inv (h : H N) : raw h⁻¹ = raw h := rfl

theorem raw_comm (g h : H N) : raw (g * h) = raw (h * g) :=
  congrArg ((N.val : ℝ) + ·) (Matrix.trace_mul_comm g.val.val h.val.val)

theorem kernel_inv (n : ℕ) (h : H N) : kernel N n h⁻¹ = kernel N n h := rfl

theorem kernel_comm (n : ℕ) (g h : H N) : kernel N n (g * h) = kernel N n (h * g) := by
  rw [kernel, kernel, raw_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing
end
