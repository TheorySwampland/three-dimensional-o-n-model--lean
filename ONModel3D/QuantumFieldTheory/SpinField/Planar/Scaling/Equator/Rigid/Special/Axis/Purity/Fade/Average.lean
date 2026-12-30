module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Reduce
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Ring

/-! Entrywise nonnegativity persists when a bit is removed by averaging.
To read a matrix entry on the remaining bits, test on the indicator of one
retained pattern, which is unchanged by the average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane (Bit data sample block)
open Equator.Plane.Bridge (Config Row area hit)
open Equator.Loop.Time.Light.Wave (restrictBits rest onRegion)
open Equator.Loop.Time.Light.Edge (average_apply restrict_flip_of_notMem onRegion_trans)
open Equator.Loop.Time.Light.Edge.Coarse (replace replace_restrict replace_rest replace_unique)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {s t u : Finset Bit} {i : Bit}

private def column (h : s ⊆ u) (y : Row s) : EuclideanSpace ℂ (Row u) :=
  WithLp.toLp 2 fun q => if restrictBits h q = y then 1 else 0

private theorem region_column (h : s ⊆ u) (M : Matrix (Row s) (Row s) ℂ)
    (y : Row s) (p : Row u) : onRegion h M (column h y) p = M (restrictBits h p) y := by
  simp only [onRegion,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,Matrix.of_apply,
    Matrix.one_apply,column]
  rw [Finset.sum_eq_single (replace h y p)]
  · rw [replace_restrict,replace_rest,ite_eq_left rfl,ite_eq_left rfl,mul_one,mul_one]
  · intro q _ hq
    by_cases h₁ : restrictBits h q = y
    · have h₂ : rest s p ≠ rest s q := fun e => hq (replace_unique h h₁ e.symm)
      rw [ite_eq_right h₂,mul_zero,zero_mul]
    rw [ite_eq_right h₁,mul_zero]
  · simp

theorem enlarge_nonneg (hst : s ⊆ t) (htu : t ⊆ u) (M : Matrix (Row s) (Row s) ℂ)
    (hm : ∀ a b, 0 ≤ M a b) :
    ∃ N : Matrix (Row t) (Row t) ℂ, onRegion (hst.trans htu) M = onRegion htu N ∧ ∀ a b, 0 ≤ N a b := by
  refine ⟨_,(onRegion_trans hst htu M).symm,fun a b => ?_⟩
  rw [onRegion,StarAlgEquiv.symm_apply_apply,Matrix.of_apply,Matrix.one_apply]
  split
  · rw [mul_one]
    exact hm _ _
  rw [mul_zero]

private theorem region_nonneg (h : s ⊆ u) {M : Matrix (Row s) (Row s) ℂ}
    (hm : ∀ a b, 0 ≤ M a b) (v : EuclideanSpace ℂ (Row u)) (hv : ∀ p, 0 ≤ v p)
    (p : Row u) : 0 ≤ onRegion h M v p := by
  simp only [onRegion,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,Matrix.of_apply,Matrix.one_apply]
  refine Finset.sum_nonneg fun q _ => mul_nonneg (mul_nonneg (hm _ _) ?_) (hv _)
  split
  · exact zero_le_one
  exact le_rfl

theorem average_nonneg (hs : s ⊆ u) (hi : i ∈ s)
    {M : Matrix (Row s) (Row s) ℂ} {N : Matrix (Row (s.erase i)) (Row (s.erase i)) ℂ}
    (hm : ∀ a b, 0 ≤ M a b)
    (he : Edge.average (hs hi) * onRegion hs M * Edge.average (hs hi) =
      onRegion ((Finset.erase_subset i s).trans hs) N * Edge.average (hs hi)) :
    ∀ a b, 0 ≤ N a b := by
  intro a b
  let h := (Finset.erase_subset i s).trans hs
  let v := column h b
  let p := replace h a (fun _ => false)
  have hv : ∀ q, 0 ≤ v q := by
    intro q
    change 0 ≤ if restrictBits h q = b then (1 : ℂ) else 0
    split
    · exact zero_le_one
    exact le_rfl
  have hfix : Edge.average (hs hi) v = v := by
    ext q : 1
    rw [average_apply]
    have heq : v (Edge.flip (hs hi) q) = v q := by
      simp only [v,column,restrict_flip_of_notMem h (hs hi) (Finset.notMem_erase i s)]
    rw [heq]
    ring
  have heq := congrArg (fun T : EuclideanSpace ℂ (Row u) →L[ℂ] EuclideanSpace ℂ (Row u) => T v) he
  change Edge.average (hs hi) (onRegion hs M (Edge.average (hs hi) v)) = onRegion h N (Edge.average (hs hi) v) at heq
  rw [hfix] at heq
  have hp : Edge.average (hs hi) (onRegion hs M v) p = N a b := by
    rw [heq,show v = column h b from rfl,region_column,replace_restrict]
  rw [← hp,average_apply]
  have hc : 0 ≤ (1/2 : ℂ) := by
    rw [Complex.nonneg_iff]
    norm_num
  exact mul_nonneg hc (add_nonneg (region_nonneg hs hm v hv _) (region_nonneg hs hm v hv _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade
end
