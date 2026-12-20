module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.PairVariation
public import MaximalCorrelation.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Projection
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Bounds, locality and strict radial inequalities for projected spin
products. See continuity/small.md, lines 62–66 and 92–96, and
embedding/association/longitudinal.md, lines 47–64. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory
open StatisticalMechanics (shift)
open StatisticalMechanics.PhaseDiagram.Hidden (ae_coord_ne_zero)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {A : Finset (Fin N)}

theorem dot_self_mem (A : Finset (Fin N)) (x : Site) (σ : SpinConfiguration N) :
    dot A x x σ ∈ Set.Icc (0 : ℝ) 1 := by
  have h (B : Finset (Fin N)) : 0 ≤ dot B x x σ :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact ⟨h A, sub_nonneg.mp ((dot_compl A x σ) ▸ h Aᶜ)⟩

theorem abs_dot_le (A : Finset (Fin N)) (x y : Site) (σ : SpinConfiguration N) :
    |dot A x y σ| ≤ 1 := by
  have hx := dot_self_mem A x σ
  have hy := dot_self_mem A y σ
  apply (sq_le_one_iff_abs_le_one _).mp
  refine le_trans ?_ ((mul_le_of_le_one_right hx.1 hy.2).trans hx.2)
  simpa only [dot, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq A (fun k => (σ x).val k) (fun k => (σ y).val k)

theorem dot_pos_ae (hg : IsGibbsState β ν) (hA : A.Nonempty) (x : Site) :
    ∀ᵐ σ ∂ν.toMeasure, 0 < dot A x x σ := by
  obtain ⟨i, hi⟩ := hA
  filter_upwards [ae_coord_ne_zero hg i x] with σ hσ
  exact (mul_self_pos.mpr hσ).trans_le
    (Finset.single_le_sum (f := fun k => (σ x).val k * (σ x).val k)
      (fun _ _ => mul_self_nonneg _) hi)

theorem dot_lt_one_ae (hg : IsGibbsState β ν) (hAc : Aᶜ.Nonempty) (x : Site) :
    ∀ᵐ σ ∂ν.toMeasure, dot A x x σ < 1 := by
  filter_upwards [dot_pos_ae hg hAc x] with σ hσ
  rw [dot_compl] at hσ
  exact sub_pos.mp hσ

theorem local_dot (μ : Measure (SpinConfiguration N)) [IsProbabilityMeasure μ]
    (A : Finset (Fin N)) (x y : Site) :
    ∃ r : ℕ, IsLocalL2 μ (Metric.closedBall 0 r) (dot A x y) := by
  obtain ⟨r, hr⟩ := exists_nat_ge (max (dist x 0) (dist y 0))
  have hc := continuous_dot A x y
  refine ⟨r, hc.measurable, hc.memLp_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  intro σ τ h
  simp only [dot, h x (Metric.mem_closedBall.mpr (le_max_left _ _ |>.trans hr)),
    h y (Metric.mem_closedBall.mpr (le_max_right _ _ |>.trans hr))]

theorem dot_shift (A : Finset (Fin N)) (x y a : Site) :
    dot A x y ∘ shift a = dot A (x + a) (y + a) := by
  rw [add_comm x a, add_comm y a]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
end
