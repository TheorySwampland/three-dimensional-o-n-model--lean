module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Start.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Internal

/-!
# The diagonal magnetic coefficient from the shear measurement

The same coefficient is tested with two unit diagonals and each of the
two real colors. This computation precedes construction of mixed kernels.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

namespace Start
open Geometry Inversion Matrix ScalarStressKernel
open StressTensor.Primary (move)


open Shear (ScalarTrace)

theorem diagonal_measurement (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : (magneticExtension K).IsConformal (fun _ => Δ))
    {N : Tensor} {s : ℝ → ℝ}
    (hform : ∀ u : Point 2, radius u = 1 → Tendsto (fun h =>
      (axisPair (magneticExtension K) Δ 0 u h - s h) / (2 * h) ^ 3) (𝓝[>] 0)
        (𝓝 (contraction (vecMulVec u u) N)))
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    charge Δ B * contraction (polarization .diagonal) N =
      -(3 * Δ) / (8 * Real.pi) * 2 ^ (3 - 2 * Δ) := by
  have ht : ScalarTrace (K 4) := fun i j _ hx =>
    Shear.kernel_pair_trace h.internal h.reconstruction.1 h.separated i j hx
  have hm : ∀ l x, Function.Injective x → magneticExtension K 4 (.inl ∘ l) x = K 4 l x :=
    fun l x _ => congrFun (magneticExtension_spin K 4 l) x
  have hk : ConformalFour (K 4) Δ := by
    intro l x hx
    refine ⟨?_, (h.primary 4 l x hx).2⟩
    simpa only [Nat.cast_ofNat] using (h.primary 4 l x hx).1
  let c := charge Δ B * contraction (polarization .diagonal) N / 2 ^ (3 - 2 * Δ)
  have hw : Tendsto (fun t => -(3 * Δ) / (8 * Real.pi * B) * shearSquare (K 4) Δ t)
      (𝓝[>] 0) (𝓝 c) := by
    refine Shear.weighted_square_of_response hk hm ?_
    intro t i
    have he := pole_limit hG hform (Shear.unit_ne_zero t) (polarization_symm .shear)
      (axisFrame_orthogonal t) one_pos (by simpa using axisFrame_diagonal t) (axisFrame_shear t) B
    have htwo : (2 : ℝ) ^ (3 - 2 * Δ) ≠ 0 := by positivity
    rw [Real.one_rpow, one_pow, div_one, mul_one] at he
    unfold c
    rw [div_mul_cancel₀ _ htwo]
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with r hr hr'
    exact ((Shear.split_trace ht hm hr hr' Δ B (polarization .shear) i i t).trans
      (ite_eq_left rfl)).symm
  have he := hb.const_mul (-(3 * Δ) / (8 * Real.pi * B))
  rw [show -(3 * Δ) / (8 * Real.pi * B) * B = -(3 * Δ) / (8 * Real.pi) by field_simp] at he
  exact (div_eq_iff (by positivity : (2 : ℝ) ^ (3 - 2 * Δ) ≠ 0)).mp
    (tendsto_nhds_unique hw he)

end Start

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
