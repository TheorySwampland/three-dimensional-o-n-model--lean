module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Univariate
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Absolute convergence permits collecting a continuous linear
operator acting on a vector by total degree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]

omit [NormedSpace ℝ T] in
theorem group_degree {ι : Type*} {f : ι → T} {x : T}
    (h : HasSum f x) (d : ι → ℕ) (S : ℕ → Finset ι)
    (hs : ∀ n i, i ∈ S n ↔ d i = n) :
    HasSum (fun n => ∑ i ∈ S n, f i) x := by
  refine (h.tsum_fiberwise d).congr_fun fun n => ?_
  have he : d ⁻¹' ({n} : Set ℕ) = ↑(S n) := Set.ext fun i => (hs n i).symm
  rw [he]
  exact (Finset.tsum_subtype' (S n) f).symm

private theorem double_sum {u : ℕ → E} {a : ℕ → E →L[ℝ] T}
    {x : E} {A : E →L[ℝ] T} (ha : HasSum a A) (hu : HasSum u x)
    (h₁ : Summable fun k => ‖a k‖) (h₂ : Summable fun k => ‖u k‖) :
    HasSum (fun p : ℕ × ℕ => a p.1 (u p.2)) (A x) := by
  have hs : Summable (fun p : ℕ × ℕ => a p.1 (u p.2)) :=
    Summable.of_norm_bounded (h₁.mul_of_nonneg h₂ (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)) fun p => (a p.1).le_opNorm _
  have he := hs.hasSum.prod_fiberwise (g := fun i => a i x) (fun i => (a i).hasSum hu)
  exact hs.hasSum_iff.mpr (he.unique ((ContinuousLinearMap.apply ℝ T x).hasSum ha))

theorem Expands.apply {f : ℝ → E} {u : ℕ → E} {A : ℝ → E →L[ℝ] T}
    {a : ℕ → E →L[ℝ] T} (ha : Expands A a) (hu : Expands f u) :
    Expands (fun t => A t (f t)) (coeffApply a u) := by
  filter_upwards [ha, hu, ha.absolute, hu.absolute] with t h₁ h₂ h₃ h₄
  have hs := group_degree (double_sum h₁ h₂ h₃ h₄) (fun p => p.1 + p.2)
    Finset.antidiagonal (fun _ _ => Finset.mem_antidiagonal)
  refine hs.congr_fun fun k => ?_
  rw [coeffApply, Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [_root_.smul_apply, map_smul, smul_smul, ← pow_add, Nat.add_sub_of_le hle]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
