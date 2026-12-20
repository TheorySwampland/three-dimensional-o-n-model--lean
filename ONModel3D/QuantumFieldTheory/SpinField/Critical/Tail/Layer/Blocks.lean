module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Tensor

/-! Trace comparison on one dyadic torus. A layer has m identical
blocks, read at possibly different locations. The intralayer weight U
couples the blocks arbitrarily. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
open scoped Topology InnerProductSpace

variable {X Y I : Type} {m : ℕ} [Fintype I] {Φ : Y → I → ℝ}

def blockLink (R : X → Fin m → Y) (K : Y → Y → ℝ) (x y : X) :=
  ∏ k, K (R x k) (R y k)

def layerFeature (R : X → Fin m → Y) (Φ : Y → I → ℝ) (x : X) : (Fin m → I) → ℝ :=
  tensor (fun i => Φ (R x i))

omit [Fintype I] in
theorem continuous_layerFeature [TopologicalSpace X] [TopologicalSpace Y]
    {R : X → Fin m → Y} (hR : Continuous R) (hΦ : Continuous Φ) :
    Continuous (layerFeature R Φ) :=
  continuous_pi fun a => continuous_finsetProd Finset.univ fun k _ =>
    (continuous_apply (a k)).comp (hΦ.comp ((continuous_apply k).comp hR))

theorem tensor_link (R : X → Fin m → Y) (Φ : Y → I → ℝ) (A : Matrix I I ℝ) :
    blockLink R (link Φ A) = link (layerFeature R Φ) (copies A m) :=
  funext fun x => funext fun y => (tensor_pair A (fun i => Φ (R x i)) (fun i => Φ (R y i))).symm

variable [DecidableEq I]

theorem identity_link (R : X → Fin m → Y) (Φ : Y → I → ℝ) :
    blockLink R (link Φ 1) = link (layerFeature R Φ) 1 := by
  funext x y
  simp only [blockLink,link,one_mulVec,dotProduct,layerFeature,tensor]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

variable [MeasurableSpace X] [TopologicalSpace X] [SecondCountableTopology X]
  [CompactSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
  {R : X → Fin m → Y} {U : X → ℝ}

def periodicIntegral (μ : Measure X) (L : ℕ) [NeZero L]
    (U : X → ℝ) (R : X → Fin m → Y) (K : Y → Y → ℝ) :=
  ∫ x, cyclic U (blockLink R K) x ∂Measure.pi (fun _ : ZMod L => μ)

theorem blocks_transfer (μ : Measure X) [IsFiniteMeasure μ] (hU : Continuous U)
    (hR : Continuous R) (hΦ : Continuous Φ) (a b : I → ℝ) (t : ℝ) (k : ℕ) :
    |periodicIntegral μ (2^(k+1)) U R (link Φ (twist a b t))| ≤
      (Fintype.card I : ℝ)^m *
        Real.exp ((2^(k+1) : ℝ) * m * (2 * size a * size b * t^2)) *
        periodicIntegral μ (2^(k+1)) U R (link Φ 1) := by
  let B := gram μ (layerFeature R Φ) U
  let T := copies (twist a b t) m
  have hb : B.IsSymm := gram_symm μ _ _
  have hψ := continuous_layerFeature hR hΦ
  have hpos : 0 ≤ (B ^ (2^(k+1))).trace :=
    le_trans (by positivity) (trace_dyadic_lower hb k)
  rw [periodicIntegral,periodicIntegral,tensor_link,identity_link,
    integral_cyclic μ hψ hU,integral_cyclic μ hψ hU,Matrix.mul_one]
  refine (trace_transfer hb T k).trans (mul_le_mul_of_nonneg_right ?_ hpos)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn := (norm_copies (twist a b t) m).trans
    (pow_le_pow_left₀ (norm_nonneg _) (twist_norm a b t) m)
  refine (pow_le_pow_left₀ (norm_nonneg T) hn _).trans_eq ?_
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp only [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
