module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Cycle
public import Mathlib.MeasureTheory.Integral.Pi

/-! The transfer trace identity for a compact layer space and a finite
column of real features. Each column index is attached to an outgoing
bond. Its incoming neighbour has index k − 1 modulo the period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
open scoped Topology InnerProductSpace

variable {X I : Type} [Fintype I] {L : ℕ} [NeZero L]
  {Φ : X → I → ℝ} {U : X → ℝ}

def link (Φ : X → I → ℝ) (T : Matrix I I ℝ) (x y : X) : ℝ :=
  Φ x ⬝ᵥ (T *ᵥ Φ y)

def layerEntry (Φ : X → I → ℝ) (T : Matrix I I ℝ) (U : X → ℝ) (i j : I) (x : X) : ℝ :=
  U x * Φ x i * (Φ x ᵥ* T) j

def cyclic (U : X → ℝ) (K : X → X → ℝ) (x : ZMod L → X) : ℝ :=
  ∏ k, U (x k) * K (x k) (x (k+1))

theorem cyclic_expand (T : Matrix I I ℝ) (x : ZMod L → X) :
    cyclic U (link Φ T) x =
      ∑ b : ZMod L → I, ∏ k, layerEntry Φ T U (b (k-1)) (b k) (x k) := by
  have he (k : ZMod L) : U (x k) * link Φ T (x k) (x (k+1)) =
      ∑ j, (U (x k) * (Φ (x k) ᵥ* T) j) * Φ (x (k+1)) j := by
    rw [link,dotProduct_mulVec,dotProduct,Finset.mul_sum]
    simp only [mul_assoc]
  simp only [cyclic,he]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hs := Equiv.prod_comp (Equiv.addRight (1 : ZMod L)) (fun k => Φ (x k) (b (k-1)))
  simp only [Equiv.coe_addRight,add_sub_cancel_right] at hs
  simp only [layerEntry,Finset.prod_mul_distrib]
  rw [hs]
  ring

variable [MeasurableSpace X] (μ : Measure X)

def gram (Φ : X → I → ℝ) (U : X → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => ∫ x, U x * Φ x i * Φ x j ∂μ

omit [Fintype I] in
theorem gram_symm (Φ : X → I → ℝ) (U : X → ℝ) : (gram μ Φ U).IsSymm := by
  apply Matrix.ext
  intro i j
  simp only [transpose_apply,gram,Matrix.of_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
  [IsFiniteMeasure μ]

omit [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
theorem continuous_layerEntry (hΦ : Continuous Φ) (hU : Continuous U)
    (T : Matrix I I ℝ) (i j : I) : Continuous (layerEntry Φ T U i j) := by
  have hp (k) := (continuous_apply k).comp hΦ
  exact (hU.mul (hp i)).mul (continuous_finsetSum _ fun k _ => (hp k).mul continuous_const)

theorem integral_layerEntry (hΦ : Continuous Φ) (hU : Continuous U)
    (T : Matrix I I ℝ) (i j : I) :
    (∫ x, layerEntry Φ T U i j x ∂μ) = (gram μ Φ U * T) i j := by
  have hp (k) : Continuous fun x => Φ x k := (continuous_apply k).comp hΦ
  have hi (k) : Integrable (fun x => U x * Φ x i * Φ x k * T k j) μ :=
    ((((hU.mul (hp i)).mul (hp k)).mul continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (x) : layerEntry Φ T U i j x = ∑ k, U x * Φ x i * Φ x k * T k j := by
    change _ * ∑ k, Φ x k * T k j = _
    simp only [Finset.mul_sum,mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => hi k),Matrix.mul_apply]
  simp only [gram,Matrix.of_apply,integral_mul_const]

variable [DecidableEq I] [SecondCountableTopology X]

theorem integral_cyclic (hΦ : Continuous Φ) (hU : Continuous U)
    (T : Matrix I I ℝ) (L : ℕ) [NeZero L] :
    (∫ x, cyclic U (link Φ T) x ∂Measure.pi (fun _ : ZMod L => μ)) =
      ((gram μ Φ U * T)^L).trace := by
  let g (b : ZMod L → I) (k : ZMod L) := layerEntry Φ T U (b (k-1)) (b k)
  have hc (b : ZMod L → I) : Continuous fun x : ZMod L → X => ∏ k, g b k (x k) :=
    continuous_finsetProd _ fun k _ => (continuous_layerEntry hΦ hU T _ _).comp (continuous_apply k)
  simp_rw [cyclic_expand]
  rw [integral_finsetSum _ (fun b _ => (hc b).integrable_of_hasCompactSupport (.of_compactSpace _)),
    trace_cycle]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_fintype_prod_eq_prod (g b),← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
  simp only [g,Equiv.coe_addRight,add_sub_cancel_right,integral_layerEntry μ hΦ hU]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
