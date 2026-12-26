module

public import ONModel3D.StatisticalMechanics.Susceptibility.Optimal.Value
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Partition

/-! Decreasing a single edge independently of the vertex radii.
The unconstrained quadratic form agrees with a feasible subgraph
until that coupling is exhausted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal

open PhaseDiagram.XY (decrease)
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (variance)

variable {I E : Type} {g₀ g : Graph I E} {q f : I → ℝ}

theorem decrease_zero (J d : E → ℝ) : decrease J d 0 = J := by
  funext e
  simp [decrease]

variable [DecidableEq E]

theorem weights_decrease (g : Graph I E) (q : I → ℝ) (e : E) (t : ℝ) :
    weights g (decrease g.coupling (Pi.single e 1) t) q =
      decrease (g.weaken q) (Pi.single e (Real.sqrt (q (g.left e)) *
        Real.sqrt (q (g.right e)))) t := by
  funext d
  rcases eq_or_ne d e with rfl | h
  · rw [weights, decrease, decrease, Pi.single_eq_same, Pi.single_eq_same, Graph.weaken]
    ring
  simp [weights, Graph.weaken, decrease, Pi.single_eq_of_ne h]

theorem feasible (e : E) {t : ℝ} (ht : t ∈ Set.Icc 0 (g.coupling e)) :
    decrease g.coupling (Pi.single e 1) t ∈ Set.Icc 0 g.coupling := by
  constructor
  · intro d
    rcases eq_or_ne d e with rfl | h
    · simpa [decrease] using sub_nonneg.mpr ht.2
    simpa [decrease, Pi.single_eq_of_ne h] using g.nonneg d
  intro d
  rcases eq_or_ne d e with rfl | h
  · simp [decrease, ht.1]
  simp [decrease, Pi.single_eq_of_ne h]

variable [Fintype I] [Fintype E]

def perturb (g : Graph I E) (q f : I → ℝ) (e : E) (t : ℝ) : ℝ :=
  value g f (decrease g.coupling (Pi.single e 1) t, q)

theorem perturb_zero (g : Graph I E) (q f : I → ℝ) (e : E) :
    perturb g q f e 0 = variance g f q := by
  rw [perturb, decrease_zero]
  exact value_eq g rfl rfl f q

theorem perturb_le (h : Bond.Best g₀ g q f) (e : E) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (g.coupling e)) : perturb g q f e t ≤ perturb g q f e 0 := by
  have hh := feasible e ht
  let g' : Graph I E := {g with coupling := decrease g.coupling (Pi.single e 1) t, nonneg := hh.1}
  have hg : Bond.Subgraph g₀ g' := ⟨h.sub.1, h.sub.2.1, hh.2.trans h.sub.2.2⟩
  rw [perturb_zero]
  exact (value_eq g (g' := g') rfl rfl f q).trans_le (h.max g' hg q h.nonneg h.le)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal
end
