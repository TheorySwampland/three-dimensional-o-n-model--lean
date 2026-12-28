module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CouplingOrder

/-! Increasing either positive field lowers the magnetization in the other coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open StatisticalMechanics.Stiffness
open scoped InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E]

open LeeYang (mean projection covariance continuous_projection)
open Critical.AxialComparison (compare_endpoints)

variable (x y : E → V) {J : E → ℝ} {a b d : V → ℝ}

theorem projection_mean (J : E → ℝ) (a b d : V → ℝ) (k : Fin 2) :
    mean (action x y J a b) (projection d k) = ∑ i, d i * M x y J a b k i := by
  have h := (continuous_action x y J a b).rexp
  simp only [M, mean, projection, Finset.sum_mul]
  have hi (i : V) : Integrable
      (fun σ : V → Spin 2 => d i * (σ i).val k * Real.exp (action x y J a b σ))
      (LeeYang.prior V 2) :=
    (((continuous_coord k i).const_mul (d i)).mul h).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [mul_assoc, integral_const_mul, mul_div_assoc]

theorem action_shiftX (J : E → ℝ) (a b d : V → ℝ) (s : ℝ) :
    action x y J (a + s • d) b =
      fun σ => action x y J a b σ + s * projection d 0 σ := by
  funext σ
  simp only [action, Slab.act, projection, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

theorem action_shiftY (J : E → ℝ) (a b d : V → ℝ) (s : ℝ) :
    action x y J a (b + s • d) =
      fun σ => action x y J a b σ + s * projection d 1 σ := by
  funext σ
  simp only [action, projection, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc]

theorem Y_anti (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (i : V) :
    M x y J (a+d) b 1 i ≤ M x y J a b 1 i := by
  have h (s : ℝ) : HasDerivAt (fun s : ℝ => - M x y J (a + s • d) b 1 i)
      (- covariance (action x y J (a + s • d) b) (fun σ => (σ i).val 1) (projection d 0)) s := by
    simp only [M, action_shiftX]
    exact (LeeYang.mean_deriv (continuous_action _ _ _ _ _) (continuous_coord 1 i)
      (continuous_projection d 0) s).neg
  have hh := compare_endpoints h (by
    intro s hs
    rw [neg_nonneg]
    refine (Slab.covariance_sum (continuous_action x y J (a + s • d) b)
      (continuous_coord 1 i) d 0).trans_le ?_
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hd j)
      (opposite x y hJ (add_nonneg ha (smul_nonneg hs.1 hd)) hb i j))
  simpa using hh

theorem X_anti (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (i : V) :
    M x y J a (b+d) 0 i ≤ M x y J a b 0 i := by
  have h (s : ℝ) : HasDerivAt (fun s : ℝ => - M x y J a (b + s • d) 0 i)
      (- covariance (action x y J a (b + s • d)) (fun σ => (σ i).val 0) (projection d 1)) s := by
    simp only [M, action_shiftY]
    exact (LeeYang.mean_deriv (continuous_action _ _ _ _ _) (continuous_coord 0 i)
      (continuous_projection d 1) s).neg

  have hh := compare_endpoints h (by
    intro s hs
    rw [neg_nonneg]
    refine (Slab.covariance_sum (continuous_action x y J a (b + s • d))
      (continuous_coord 0 i) d 1).trans_le ?_
    refine Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hd j) ?_
    rw [LeeYang.covariance_comm]
    exact opposite x y hJ ha (add_nonneg hb (smul_nonneg hs.1 hd)) j i)
  simpa using hh

theorem log_Z_shift (J : E → ℝ) (a b : V → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (Z x y J a (t • b)))
      (∑ i, b i * M x y J a (s • b) 1 i) s := by
  have h (t : ℝ) : action x y J a (t • b) =
      fun σ => action x y J a 0 σ + t * projection b 1 σ := by
    simpa only [zero_add] using action_shiftY x y J a 0 b t
  rw [← projection_mean]
  simp only [Z, h]
  exact LeeYang.log_partition_deriv (continuous_action _ _ _ _ _) (continuous_projection _ _) _

theorem log_orthogonal (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    Real.log (Z x y J (a+d) b) - Real.log (Z x y J a b) ≤
      Real.log (Z x y J (a+d) 0) - Real.log (Z x y J a 0) := by
  have hh := compare_endpoints (fun s =>
    (log_Z_shift x y J a b s).sub (log_Z_shift x y J (a+d) b s)) (by
      intro s hs
      exact sub_nonneg.mpr (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Y_anti x y hJ ha (smul_nonneg hs.1 hb) hd i) (hb i)))
  simp only [Pi.sub_apply, zero_smul, one_smul] at hh
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane
end
