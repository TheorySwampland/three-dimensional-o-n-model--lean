module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Report
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedBound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.SignalMoment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Measurable
import Mathlib.Tactic.Positivity

/-! The root of an arbitrary strain on one design is continuous in the spins and
linear in the strain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight Bounded affine)
open Stress.Fixed.Construction.Mesh.Grid (Regular Included twelfth noise noise_integral dimension
  factor)

section Table

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I} {a B M L D : ℝ} {r : ℕ}
    {w : Weight I}

theorem chain_continuous (h : Regular ν r a B T) (ha : 0 < a) (hB : 1 ≤ B) (M : ℝ)
    (w : Weight I) (n : ℕ) : Continuous fun y => Response.Root.chain ν M w T y n := by
  classical
  apply Continuous.const_mul
  refine continuous_finsetSum _ fun i _ => ?_
  by_cases hi : Included T M n i
  · simp only [ite_eq_left hi]
    refine continuous_finsetSum _ fun b _ => continuous_const.mul ?_
    exact Posterior.continuous_mixed
      (fun u => (h.signal ν (Or.inl rfl) u).window ha hB)
      (fun k b j => (h.velocity k b j).window ha hB) n i b
  simp only [ite_eq_right hi]
  exact continuous_const

theorem root_continuous (h : Regular ν r a B T) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hD : 0 ≤ D) (hw : Bounded T M D w) (hL : ∀ u σ, |T.signal u σ| ≤ L)
    (hc : ∀ u, Continuous (T.signal u)) : Continuous (Response.Root.root ν M w T) := by
  have hs : Continuous (Response.Root.strain ν M w T) :=
    (chain_continuous h ha hB M w 2).add (chain_continuous h ha hB M w 3)
  refine continuous_of_dominated
    (F := fun σ ξ => Response.Root.strain ν M w T (Grid.report T σ ξ))
    (bound := fun ξ => (D / 4096 * factor a B M I) *
      (1 + Fintype.card (I × Fin 2) * L^12 + twelfth ξ))
    (fun σ => (hs.comp (continuous_pi fun u =>
      continuous_const.add (continuous_apply u))).aestronglyMeasurable)
    (fun σ => .of_forall fun ξ => ?_)
    (((integrable_const _).add (noise_integral I).1).const_mul _)
    (.of_forall fun ξ => hs.comp (continuous_pi fun u => (hc u).add continuous_const))
  refine (Response.Root.strain_report h ha hB hM hD hw σ ξ).trans ?_
  have hf : 0 ≤ D / 4096 * factor a B M I :=
    mul_nonneg (by positivity) (Grid.factor_nonneg ha hB hM I)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (Grid.twelfth_le fun u => hL u σ)) le_rfl) hf

end Table

variable (W : Grid.Window) (ν : Grid.Law) (H : Grid.Marks) {k : ℕ} (ℓ : ℝ) {M : ℝ}

private theorem entry_le (A : Stress.Tensor) (i j : Fin 3) : |A i j| ≤ ∑ i, ∑ j, |A i j| :=
  (Finset.single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

private theorem size_nonneg (A : Stress.Tensor) : 0 ≤ ∑ i, ∑ j, |A i j| :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem net_continuous (hk : 1 ≤ (k:ℝ)) (hM : 1 ≤ M) (A : Stress.Tensor)
    (ω : Grid.Net.Public H) : Continuous (Response.Root.root ν M
      (affine A (Grid.Net.table W ν H k ℓ M ω)) (Grid.Net.table W ν H k ℓ M ω)) := by
  obtain ⟨B,hB,hv⟩ := valid W ν H ℓ hk hM
  obtain ⟨L,hL⟩ := hv.bounded
  exact root_continuous (hv.regular ω) one_pos hB hM (mul_nonneg (by norm_num) (size_nonneg A))
    (Response.Root.bounded_affine (hv.regular ω).center hM (size_nonneg A) (entry_le A))
    (hL ω) (fun _ => Signal.continuous_field _ _ _)

private theorem net_integrable (hk : 1 ≤ (k:ℝ)) (hM : 1 ≤ M) (A : Stress.Tensor) :
    let P := Grid.Net.plan W ν H k ℓ M
    Response.Root.WeightIntegrable P ν M fun ω => affine A (P.data ω) := by
  obtain ⟨B,hB,hv⟩ := valid W ν H ℓ hk hM
  exact Response.Root.weight_integrable hv one_pos hB hM (mul_nonneg (by norm_num) (size_nonneg A))
    (fun ω => Response.Root.bounded_affine (hv.regular ω).center hM (size_nonneg A) (entry_le A))
    (Response.Root.measurable_affine hv.measurable A)

/-- The root is additive in its strain. -/
theorem net_add (hk : 1 ≤ (k:ℝ)) (hM : 1 ≤ M) (A B : Stress.Tensor) (ω : Grid.Net.Public H) :
    let T := Grid.Net.table W ν H k ℓ M ω
    Response.Root.root ν M (affine (A + B) T) T =
      Response.Root.root ν M (affine A T) T + Response.Root.root ν M (affine B T) T := by
  intro T
  have h := (net_integrable W ν H ℓ hk hM A).add_root (net_integrable W ν H ℓ hk hM B) ω
  have he : affine (A + B) T = affine A T + affine B T := by
    funext n i b
    exact Chain.weight_add n A B (T.pos ∘ i) b
  rw [he]
  exact h

/-- The root is homogeneous in its strain. -/
theorem net_smul (s : ℝ) (A : Stress.Tensor) (ω : Grid.Net.Public H) :
    let T := Grid.Net.table W ν H k ℓ M ω
    Response.Root.root ν M (affine (s • A) T) T = s • Response.Root.root ν M (affine A T) T := by
  intro T
  have he : affine (s • A) T = s • affine A T := by
    funext n i b
    exact Chain.weight_smul n A s (T.pos ∘ i) b
  rw [he]
  exact Response.Root.root_smul ν M (affine A T) T s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
