module

public import ONModel3D.StatisticalMechanics.Susceptibility.Gram.Projection

/-! Identify the signed two- and four-leg readings of a weakened graph with
the planar tables used in the finite-graph Lee–Yang comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Gram

open QuantumFieldTheory.SpinField.NonGaussian
open Bridge.Chain.Projection
open PhaseDiagram.Decay.Product (table labels table_symm)
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : Bridge.Graph I E) (q f : I → ℝ)

theorem two_eq (a : I) :
    PhaseDiagram.Decay.Graph.two (N := 2) g.left g.right (g.weaken q) 0 1
      (profile f q) (profile (Pi.single a 1) q) = Bridge.Chain.spread g f q a := by
  rw [PhaseDiagram.Decay.Graph.two, table_symm, table, ← chosen_one, ← component_mean]
  refine congrArg (StatisticalMechanics.LeeYang.mean (LY.energy g q)) (funext fun σ => ?_)
  simp only [component, labels, Multiset.map_singleton, Multiset.prod_singleton,
    point_eq, value_eq q f, pow_zero, one_mul, pow_one, one_end]
  rw [mul_comm]

theorem four_eq (a b : I) :
    table (N := 2) g.left g.right (g.weaken q) 0 1 {profile f q, profile f q}
      {profile (Pi.single a 1) q, profile (Pi.single b 1) q} = Bond.same g q f a b := by
  rw [table_symm, table, ← chosen_two, ← component_mean]
  refine congrArg (StatisticalMechanics.LeeYang.mean (LY.energy g q)) (funext fun σ => ?_)
  simp only [component, labels, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, point_eq,
    value_eq q f, pow_zero, one_mul, two_ends, sq]
  rw [mul_comm]

/-- The two positive point legs need not be equal. -/
theorem entry (a b : I) :
    Bond.same g q f a b ≤ 2 * Bridge.Chain.spread g f q a * Bridge.Chain.spread g f q b := by
  have h := PhaseDiagram.Decay.Graph.deficit_nonneg (N := 2) (i := 0) (j := 1) (by decide)
    (u := g.left) (v := g.right) (g.weaken_nonneg q) (profile f q)
      (point_nonneg q a) (point_nonneg q b)
  rw [PhaseDiagram.Decay.Graph.deficit, two_eq, two_eq, four_eq] at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Gram
end
