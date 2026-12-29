module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Plan
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Centering and averaging a regular Gaussian plan preserve the
continuity and finite support of its scalar readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open MeasureTheory Filter
open Stress.Fixed
open Stress.Fixed.Construction.Mesh

variable {P : Grid.Plan} {ν : Grid.Law} {a B D ℓ M K : ℝ} {r : ℕ}

theorem plan_entry (h : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hK : 0 < K) (hℓ : 0 < ℓ) (hroot : ∀ ω p, Continuous (Grid.root ν M p (P.data ω)))
    (p : Part) :
    Continuous (P.scalars ν ℓ M K p) ∧
      DependsOn (P.scalars ν ℓ M K p) (box r : Set Site) := by
  refine ⟨?_, (h.controlled ha hB hM hK.le hℓ p).support⟩
  obtain ⟨L,hL⟩ := h.bounded
  change Continuous (fun σ => K * ℓ⁻¹ ^ 3 *
    ∫ ω, Grid.centered ν (Grid.root ν M p (P.data ω)) σ ∂P.law.toMeasure)
  apply Continuous.const_mul
  refine continuous_of_dominated
    (bound := fun _ => Grid.cost a B M P.I (L^12) +
      Grid.cost a B M P.I (Grid.signalMoment a B))
    (fun σ => ((h.measurable.centered ν p).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (fun σ => ae_of_all _ fun ω => ?_) (integrable_const _)
    (ae_of_all _ fun ω => (hroot ω p).sub continuous_const)
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans
    (add_le_add ((h.regular ω).root_le ha hB hM (hL ω) p σ)
      ((h.regular ω).controlled_root ha hB hM (hL ω) p).abs_mean)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
