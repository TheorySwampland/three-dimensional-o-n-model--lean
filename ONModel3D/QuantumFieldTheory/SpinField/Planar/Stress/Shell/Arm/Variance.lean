module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Specification
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-!
# Free-box variance of the aligned magnetization

The estimate uses the full dot product. Summing over displacements
counts each site at most once for each choice of the marked spin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Construction Scaling.Thermal.Dose
open scoped InnerProductSpace

namespace Arm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {k r : ℕ} {x : Site}

/-- The unnormalized projection of all spins in a box onto the aligned axis. -/
def signal (k : ℕ) (σ : SpinConfiguration 2) : ℝ :=
  ⟪∑ x ∈ box k, (σ x).val, XY.axis.val⟫_ℝ

theorem continuous_signal (k : ℕ) : Continuous (signal k) :=
  (continuous_finsetSum _ fun x _ => continuous_spin 2 x).inner continuous_const

theorem signal_dependsOn (k : ℕ) : DependsOn (signal k) (box k : Set Site) := by
  intro σ τ h
  unfold signal
  rw [Finset.sum_congr (s₁ := box k) rfl (fun x hx => congrArg Subtype.val (h x hx))]

private theorem pair_bound (hν : IsFreeBoundaryState betaChi ν) {y : Site}
    (hx : x ∈ box k) (hy : y ∈ box k) :
    pair (freeCube k) x y ≤ spinTwoPoint ν (y - x) := by
  have hsub : box k ⊆ box (4 * k) := Cut.box_subset (by omega)
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]
  have he : freeCube k = XY.freeLaw betaChi (box (4 * k)) := by
    rw [XY.freeLaw, ContactGrid.aligned_exterior]
    rfl
  rw [he]
  exact pair_free_le NonGaussian.Threshold.betaChi_pos.le (hsub hx) (hsub hy)

theorem variance (hν : IsFreeBoundaryState betaChi ν) (hkr : 2 * k ≤ r) :
    (∫ σ, |signal k σ| ∂(freeCube k).toMeasure)^2 ≤ (box k).card * boxSum ν r := by
  let Y (σ : SpinConfiguration 2) :=
    ∑ x ∈ box k, ∑ y ∈ box k, ⟪(σ x).val, (σ y).val⟫_ℝ
  have hi (x y : Site) : Integrable
      (fun σ : SpinConfiguration 2 => ⟪(σ x).val, (σ y).val⟫_ℝ) (freeCube k).toMeasure :=
    ((continuous_spin 2 x).inner (continuous_spin 2 y)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj (x : Site) := integrable_finsetSum (box k) fun y _ => hi x y
  have hy : Integrable Y (freeCube k).toMeasure :=
    integrable_finsetSum (box k) fun x _ => hj x
  have hle (σ : SpinConfiguration 2) : (signal k σ)^2 ≤ Y σ := by
    have hh := abs_real_inner_le_norm (∑ x ∈ box k, (σ x).val) XY.axis.val
    have ha : ‖XY.axis.val‖ = 1 := norm_eq_of_mem_sphere XY.axis
    rw [ha, mul_one] at hh
    have h := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs, ← real_inner_self_eq_norm_sq, sum_inner, sum_inner] at h
    simpa only [signal, sum_inner, inner_sum, Y] using h
  refine (integral_abs_sq_le (freeCube k) (continuous_signal k)).trans ?_
  refine (integral_mono (((continuous_signal k).pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _)) hy hle).trans ?_
  unfold Y
  rw [integral_finsetSum _ (fun x _ => hj x)]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y)]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  exact (Finset.sum_le_sum fun y hy => pair_bound hν hx hy).trans
    (sum_spinTwoPoint_le (NonGaussian.Threshold.twoPoint_nonneg hν)
      fun _ hy => Cut.box_subset hkr (sub_mem_double_box hy hx))

end Arm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
