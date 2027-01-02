module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Laurent.Compact
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring

/-! One exponential moment dominates every translated row. A locally convergent sequence with vanishing residual therefore has an exact homogeneous limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Laurent

open Filter
open Exterior (Rated weight weight_pos)
open scoped Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {σ : ι → ℤ} {A : ι → E →L[ℝ] V}
    {γ ρ R B C : ℝ} {Y : ℤ → E} {Z : ℤ → V}

theorem dominate (hr : 0 < ρ) (hl : ρ ≤ 1) (hg : ρ ≤ γ)
    (hy : Rated γ Y 1) (n : ℤ) (i : ι) :
    ‖A i (Y (n + σ i))‖ ≤ (weight ρ n)⁻¹ * (‖A i‖ * (weight ρ (σ i))⁻¹) := by
  have ht := atTime hr hg hy (n+σ i)
  rw [mul_one] at ht
  have hi : (weight ρ (n+σ i))⁻¹ ≤ (weight ρ n * weight ρ (σ i))⁻¹ :=
    by
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (mul_pos (weight_pos hr _) (weight_pos hr _))
        (submultiplicative hr hl n (σ i))
  refine ((A i).le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_left (ht.trans hi) (norm_nonneg _)).trans_eq ?_
  rw [mul_inv]
  ring

variable [CompleteSpace V] {u : ℕ → ℤ → E} {r : ℕ → ℝ}

theorem homogeneous (hr : ρ ∈ Set.Ioo (0:ℝ) 1)
    (hs : Summable fun i => ‖A i‖ * (weight ρ (σ i))⁻¹)
    (hg : ∀ j, ρ ≤ r j) (hu : ∀ j, Rated (r j) (u j) 1)
    (ht : ∀ n, Tendsto (fun j => u j n) atTop (𝓝 (Y n)))
    (hz : ∀ n, Tendsto (fun j => applyLine σ A (u j) n) atTop (𝓝 0))
    (n : ℤ) : HasSum (fun i => A i (Y (n+σ i))) 0 := by
  have hd := hs.mul_left (weight ρ n)⁻¹
  have hp (i : ι) : Tendsto (fun j => A i (u j (n+σ i))) atTop
      (𝓝 (A i (Y (n+σ i)))) :=
    ((A i).continuous.tendsto _).comp (ht _)
  have hb (j : ℕ) (i : ι) : ‖A i (u j (n+σ i))‖ ≤
      (weight ρ n)⁻¹ * (‖A i‖ * (weight ρ (σ i))⁻¹) :=
    dominate hr.1 hr.2.le (hg j) (hu j) n i
  have hf := tendsto_tsum_of_dominated_convergence
    (f := fun j i => A i (u j (n+σ i))) (g := fun i => A i (Y (n+σ i)))
    hd hp (.of_forall hb)
  have hh : Summable fun i => A i (Y (n+σ i)) :=
    .of_norm_bounded hd fun i => le_of_tendsto (hp i).norm (.of_forall fun j => hb j i)
  have he := tendsto_nhds_unique hf (hz n)
  exact he ▸ hh.hasSum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Laurent
end
