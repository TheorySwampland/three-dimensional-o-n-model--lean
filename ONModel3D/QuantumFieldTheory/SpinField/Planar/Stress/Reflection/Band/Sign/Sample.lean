module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Sample.Edge

/-! # The full bond law under the finite free Gibbs measure -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open Band.Path
open LayerBridge.Twist
open Classical

namespace Sign.Sample

variable {Ω : Finset Site}

theorem point_weight (ω : BondState Ω) (u : Pattern 2 Ω) (τ : Node Ω → Bool) :
    readWeight ω (rotate (pick u τ) u) =
      if (graph (full Ω)).Aligned (flat ω) τ then
        ∏ e, edge (strength u e) (flat ω e) else 0 := by
  rw [readWeight_eq, ← Band.Sign.Partition.product_constrained]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [coordinate, coordinate, Tail.FK.edge_signed, radius_abs, radius_abs, ← mul_assoc]
  rfl

theorem sign_sum (ω : BondState Ω) (u : Pattern 2 Ω) :
    (∑ τ : Node Ω → Bool, readWeight ω (rotate τ u)) = jointWeight u ω := by
  rw [← Equiv.sum_comp (pick u) (fun τ => readWeight ω (rotate τ u)), jointWeight,
    Network.multiplicity, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun τ _ => ?_
  · ext τ
    simp only [Finset.mem_univ]
  · rw [point_weight]
    simp only [mul_ite, mul_one, mul_zero]

theorem continuous_readWeight (ω : BondState Ω) : Continuous (readWeight ω) :=
  ((continuous_kernel ω).comp (continuous_fill Ω (exterior 0))).mul
    (continuous_weight betaChi Ω 0)

theorem joint_integral (ω : BondState Ω) :
    (∫ u, jointWeight u ω ∂reference 2 Ω) =
      Fintype.card (Node Ω → Bool) * ∫ u, readWeight ω u ∂reference 2 Ω := by
  have hi (τ : Node Ω → Bool) : Integrable (fun u => readWeight ω (rotate τ u))
      (reference 2 Ω) := ((continuous_readWeight ω).comp
        (rotate τ).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (τ : Node Ω → Bool) :
      (∫ u, readWeight ω (rotate τ u) ∂reference 2 Ω) =
        ∫ u, readWeight ω u ∂reference 2 Ω :=
    (signAction_preserving (fun x => τ (0,x)) (fun x => τ (1,x))).integral_comp
      (rotate τ).measurableEmbedding (readWeight ω)
  simp only [← sign_sum, integral_finsetSum _ (fun τ _ => hi τ),
    he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Sign.Sample

open Band.Sign.Sample

theorem jointWeight_law (Ω : Finset Site) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω : BondState Ω,
      (∫ σ, kernel ω σ ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure) =
        C * ∫ u : Pattern 2 Ω, jointWeight u ω ∂reference 2 Ω := by
  let N := (Fintype.card (Node Ω → Bool) : ℝ)
  let Z := ∫ u, ONModel3D.weight betaChi Ω 0 u ∂reference 2 Ω
  have hN : 0 < N := by unfold N; positivity
  have hZ : 0 < Z := ONModel3D.StatisticalMechanics.partition_pos _ _ _
  refine ⟨(N * Z)⁻¹, by positivity, fun ω => ?_⟩
  rw [joint_integral]
  change (∫ σ, (⟨kernel ω, continuous_kernel ω⟩ : C(SpinConfiguration 2, ℝ)) σ
    ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure) = _
  rw [integral_volumeLaw, finiteExpectation]
  change (∫ u, readWeight ω u ∂reference 2 Ω) / Z =
    (N * Z)⁻¹ * (N * ∫ u, readWeight ω u ∂reference 2 Ω)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
