module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Symmetry

/-! The unshifted law of the two planes. The two central coordinates are independent conditionally on the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream

open Finset MeasureTheory PhaseDiagram Moderate
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ}

variable {Δ : ℝ}
namespace Graph
variable (G : Graph N V E)


theorem continuous_A (i : V) (p : Bool) :
    Continuous (fun σ => G.A σ i p) := by
  cases p <;> simp only [A,Bool.false_eq_true,ite_false,ite_true] <;>
    exact (QuantumFieldTheory.SpinField.Critical.Charge.continuous_coord _ _).comp
      (continuous_apply i)

theorem continuous_μ : Continuous G.μ :=
  continuous_pi fun l => continuous_const.mul
    ((G.continuous_A (G.u l.1) l.2).add (G.continuous_A (G.v l.1) l.2))

theorem continuous_start : Continuous G.start :=
  continuous_fst.prodMk ((G.continuous_μ.comp continuous_fst).add continuous_snd)

theorem continuous_drift : Continuous G.drift :=
  continuous_pi fun i =>
    ((G.continuous_A (corner G.u G.v i.1) i.2).comp continuous_fst).mul
      (Complex.continuous_conj.comp ((continuous_apply _).comp continuous_snd))

variable [Fintype V] [Fintype E]

omit [Fintype V] in
theorem continuous_H : Continuous G.H := by
  unfold H exchange
  fun_prop

instance pool_probability : IsProbabilityMeasure G.pool := by
  have := Record.law_probability G.continuous_H
  unfold pool
  exact (Measure.isProbabilityMeasure_map_iff G.continuous_start.measurable.aemeasurable).mpr
    inferInstance

instance law_probability (m : ℕ) (Δ : ℝ) : IsProbabilityMeasure (G.law m Δ) := by
  unfold law
  infer_instance

omit [Fintype V] in
theorem center_preserving (σ : V → Spin N) :
    MeasurePreserving (fun C => G.μ σ + C)
      (Measure.pi fun _ : Center E => Normal.gauss G.β 0)
      (Measure.pi fun l => Normal.gauss G.β (G.μ σ l)) :=
  measurePreserving_pi _ _ (fun l => Normal.shift G.β (G.μ σ l))

end Graph

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream
end
