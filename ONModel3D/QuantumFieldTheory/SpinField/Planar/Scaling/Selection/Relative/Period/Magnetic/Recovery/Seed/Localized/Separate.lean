module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A separating family of exterior tests remains separating in the limit when the inputs are allowed to grow. The argument uses compactness only on the finite low band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Filter Finset Module
open scoped Topology Classical

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem motion {f : ℕ → E →ₗ[ℝ] ℝ} {g : E →ₗ[ℝ] ℝ}
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {z : ℕ → E} {x : E} (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n => f n (z n)) atTop (𝓝 (g x)) := by
  let b := finBasis ℝ E
  have he (L : E →ₗ[ℝ] ℝ) (x : E) : ∑ i, b.coord i x * L (b i) = L x := by
    simpa only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply] using congrArg L (b.sum_repr x)
  rw [← he g x]
  refine (tendsto_finsetSum univ fun i _ =>
    (((b.coord i).continuous_of_finiteDimensional.tendsto x).comp hz).mul (h (b i))).congr ?_
  exact fun n => he _ _

theorem bounded_separation {f : I → ℕ → E →ₗ[ℝ] ℝ} {g : I → E →ₗ[ℝ] ℝ}
    (h : ∀ i x, Tendsto (fun n => f i n x) atTop (𝓝 (g i x)))
    (hg : ∀ x, (∀ i, g i x = 0) → x = 0)
    {z : ℕ → E} (hb : ∀ n, ‖z n‖ ≤ 1)
    (hz : ∀ i, Tendsto (fun n => f i n (z n)) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  have hm (n) : z (φ n) ∈ Metric.closedBall (0:E) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hb _
  obtain ⟨x,_,ψ,hψ,hx⟩ := (isCompact_closedBall (0:E) 1).tendsto_subseq hm
  have he : x = 0 := by
    apply hg
    intro i
    have ht := hφ.comp hψ.tendsto_atTop
    exact tendsto_nhds_unique (motion (f := fun n => f i (φ (ψ n)))
      (g := g i) (fun y => (h i y).comp ht) hx) ((hz i).comp ht)
  exact ⟨ψ,he ▸ hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
