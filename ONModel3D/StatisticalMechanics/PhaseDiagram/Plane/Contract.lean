module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Blocks

/-! The negative rank-one perturbation of continuity/plane.md, lines 26–43,
on the finite features of continuity/tail.md, lines 9–33. The transfer
bound uses the tensor and trace comparison from Critical.Tail.Layer.Blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Plane

open Matrix MeasureTheory QuantumFieldTheory.SpinField.Critical.Tail
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

def contract (a : I → ℝ) (t : ℝ) : Matrix I I ℝ := 1 - t • vecMulVec a a

theorem contract_pair (a : I → ℝ) (t : ℝ) (x y : I → ℝ) :
    x ⬝ᵥ (contract a t *ᵥ y) = x ⬝ᵥ y - t * ((x ⬝ᵥ a) * (y ⬝ᵥ a)) := by
  rw [contract, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, vecMulVec_mulVec, dotProduct_comm y a, dotProduct_smul]
  rfl

theorem contract_norm {a : I → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : t * Layer.size a ≤ 2) :
    ‖contract a t‖ ≤ 1 := by
  refine Layer.norm_le_of_square _ zero_le_one fun x => ?_
  have hs (v : I → ℝ) : (∑ i, v i ^ 2) = v ⬝ᵥ v := by simp only [dotProduct, sq]
  have he : (contract a t *ᵥ x) ⬝ᵥ (contract a t *ᵥ x) =
      x ⬝ᵥ x - t * (2 - t * Layer.size a) * (x ⬝ᵥ a)^2 := by
    rw [contract_pair, dotProduct_comm (contract a t *ᵥ x) x,
      dotProduct_comm (contract a t *ᵥ x) a, contract_pair, contract_pair,
      dotProduct_comm a x, Layer.size, hs]
    ring
  rw [one_pow, one_mul, hs, hs, he]
  exact sub_le_self _ (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ha)) (sq_nonneg _))

variable {X Y : Type} [MeasurableSpace X] [TopologicalSpace X] [SecondCountableTopology X]
  [CompactSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] {m : ℕ}
  {R : X → Fin m → Y} {U : X → ℝ} {Φ : Y → I → ℝ}

theorem blocks_contract (μ : Measure X) [IsFiniteMeasure μ] (hU : Continuous U)
    (hR : Continuous R) (hΦ : Continuous Φ) {a : I → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (ha : t * Layer.size a ≤ 2) (k : ℕ) :
    |Layer.periodicIntegral μ (2^(k+1)) U R (Layer.link Φ (contract a t))| ≤
      (Fintype.card I : ℝ)^m * Layer.periodicIntegral μ (2^(k+1)) U R (Layer.link Φ 1) := by
  let B := Layer.gram μ (Layer.layerFeature R Φ) U
  let T := Layer.copies (contract a t) m
  have hb : B.IsSymm := Layer.gram_symm μ _ _
  have hψ := Layer.continuous_layerFeature hR hΦ
  have hpos : 0 ≤ (B ^ (2^(k+1))).trace :=
    le_trans (by positivity) (Layer.trace_dyadic_lower hb k)
  have hT : ‖T‖ ≤ 1 :=
    (Layer.norm_copies (contract a t) m).trans (pow_le_one₀ (norm_nonneg _) (contract_norm ht ha))
  rw [Layer.periodicIntegral, Layer.periodicIntegral, Layer.tensor_link, Layer.identity_link,
    Layer.integral_cyclic μ hψ hU, Layer.integral_cyclic μ hψ hU, Matrix.mul_one]
  refine (Layer.trace_transfer hb T k).trans (mul_le_mul_of_nonneg_right ?_ hpos)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hT)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Plane
end
