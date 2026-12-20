module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Gaussian
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.VectorBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Reading

/-! Single-site vector polynomials on the full lattice, embedding/polynomial.md
(1) and (5). The zero-mean source estimate is uniform over stationary laws.
Centering in every finite source uses ergodicity of the original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace PolynomialField

open Infrared

variable {N M : ℕ+} {β : ℝ} {Q : Spin N → SpinSpace M}

theorem continuous_of_coordinates (hQ : ∀ j : Fin M, IsPolynomial (fun x => Q x j)) :
    Continuous Q :=
  (PiLp.continuous_toLp 2 (fun _ : Fin M => ℝ)).comp
    (continuous_pi fun j => (hQ j).continuous)

theorem exists_periodic_bound (hβ : 0 < β)
    (hQ : ∀ j : Fin M, IsPolynomial (fun x => Q x j)) :
    ∃ D : ℝ, 0 ≤ D ∧ PeriodicBound β D Q := by
  have hc := continuous_of_coordinates hQ
  obtain ⟨D,hD,h⟩ := exists_vector_bound hc (fun j => (hQ j).dominated hβ)
  refine ⟨D,hD,?_⟩
  intro g t
  filter_upwards [eventually_injOn_dyadic (g.support ∪ (laplace g).support)] with k hi
  have he (η : Periodic.Config N k) :
      evaluate Q (laplace g) (extendPeriod (dyadicProjection k) η) =
        ∑ j, StatMech.FrontierA.isingTorusDirichletBilinear (periodFields k g j)
          (fun y => Q (η y) j) :=
    pair_laplace_period g (fun y => Q (η y))
  rw [torusState,integral_periodLaw _ _
    (F := fun σ => Real.exp (t * evaluate Q (laplace g) σ))
    ((continuous_evaluate hc _).const_mul t).rexp,← period_energy_eq_cost_of_injOn g hi]
  simp_rw [he]
  exact h (periodFields k g) t

theorem exists_centered_bound (hβ : 0 < β)
    (hQ : ∀ j : Fin M, IsPolynomial (fun x => Q x j)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ μ : ProbabilityMeasure (SpinConfiguration N),
      IsErgodicGibbsState β μ → CenteredBound D μ Q := by
  obtain ⟨D,hD,h⟩ := exists_periodic_bound hβ hQ
  exact ⟨D,hD,fun _ he => h.centered hD he (continuous_of_coordinates hQ)⟩

end PolynomialField

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
