module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Recipe
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Regroup the pairing of the moving graph and its evaluation by
total degree. Absolute summability is used only for this regrouping. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Finset
open scoped Classical

variable {G V : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Operation G} {r k m n l : ℕ} {T : ℕ → ℕ → G →ₗ[ℝ] ℝ}
    {P : ℕ → ℕ → G}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {x : H}
    {F : ℕ → H →L[ℝ] ℝ} {f : H →L[ℝ] ℝ} {X : ℕ → H} {t : ℝ}

theorem pairing (hX : HasSum X x) (hF : HasSum F f)
    (hx : Summable fun i => ‖X i‖) (hf : Summable fun j => ‖F j‖) :
    HasSum (fun n => ∑ i ∈ range (n+1), F (n-i) (X i)) (f x) := by
  let Z := fun p : ℕ × ℕ => F p.2 (X p.1)
  have hz : Summable Z := by
    apply Summable.of_norm
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
      (hx.mul_of_nonneg hf (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    rw [mul_comm]
    exact (F i.2).le_opNorm _
  have h₁ : HasSum Z (f x) := by
    have h₂ := hz.hasSum.prod_fiberwise (g := fun i => f (X i))
      (fun i => (ContinuousLinearMap.apply ℝ ℝ (X i)).hasSum hF)
    exact h₂.unique (f.hasSum hX) ▸ hz.hasSum
  have h₂ := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr h₁
  refine h₂.sigma (fun n => ?_)
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F j (X i)),
    ← Finset.sum_finset_coe]
  exact hasSum_fintype _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
