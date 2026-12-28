module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure

/-! The centered second and fourth cumulants and their expressions
in the first four moments of a real spin observable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant

open StatisticalMechanics LeeYang LayerBridge.Capacity

variable {V : Type} [Fintype V] {N : ℕ+} {H X : (V → Spin N) → ℝ}

theorem variance (hH : Continuous H) (hX : Continuous X) :
    mean H (fun σ => (X σ - mean H X) ^ 2) =
      mean H (fun σ => X σ ^ 2) - mean H X ^ 2 := by
  let u := mean H X
  have he (σ) : (X σ - u) ^ 2 = (X σ ^ 2 - (2*u) * X σ) + u ^ 2 := by ring
  change mean H (fun σ => (X σ - u) ^ 2) = _
  simp only [he]
  rw [mean_add H _ _ hH,mean_sub H _ _ hH,mean_const_mul,mean_const hH] <;> try fun_prop
  unfold u
  ring

theorem centered (hH : Continuous H) (hX : Continuous X) :
    mean H (fun σ => (X σ - mean H X) ^ 4) -
        3 * mean H (fun σ => (X σ - mean H X) ^ 2) ^ 2 =
      mean H (fun σ => X σ ^ 4) - 4 * mean H X * mean H (fun σ => X σ ^ 3) -
      3 * mean H (fun σ => X σ ^ 2) ^ 2 + 12 * mean H X ^ 2 * mean H (fun σ => X σ ^ 2) -
      6 * mean H X ^ 4 := by
  let u := mean H X
  have he (σ) : (X σ - u) ^ 4 =
      X σ ^ 4 - ((4*u) * X σ ^ 3 - ((6*u^2) * X σ ^ 2 - ((4*u^3) * X σ - u ^ 4))) := by ring
  rw [variance hH hX]
  change mean H (fun σ => (X σ - u) ^ 4) - _ = _
  simp only [he]
  rw [mean_sub H _ _ hH,mean_sub H _ _ hH,mean_sub H _ _ hH,mean_sub H _ _ hH,
    mean_const hH,mean_const_mul,mean_const_mul,mean_const_mul] <;> try fun_prop
  unfold u
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant
