module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Late
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Radius
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Norm

/-! The reflected square of two equal legs at a point and one opposite leg, by one
exchange of labels, large-charge/labelexchange.md (1) and tensorhardy.md (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Finset MeasureTheory
open Growth (table labels triple)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem mul_le_of_sqrt {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : √(A * B) ≤ √C + √D) : A * B ≤ 2 * (C + D) := by
  have h1 := Real.sq_sqrt (mul_nonneg hA hB)
  have h2 := Real.sq_sqrt hC
  have h3 := Real.sq_sqrt hD
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  nlinarith [sq_nonneg (√C - √D)]

/-- Four legs cost the two pairings. -/
theorem four_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hE : Growth.Exchange i j ν)
    (a b c d : Site) : table i j ν {a, b} {c, d} ≤
      2 * (charge i j 1 ν (c - a) * charge i j 1 ν (d - b) +
        charge i j 1 ν (d - a) * charge i j 1 ν (c - b)) := by
  have hn (P M : Multiset Site) := Growth.Chain.table_nonneg (i := i) (j := j) hij h P M
  have he := hE.cross 0 0 a b c d
  have h0 : table i j ν 0 0 = 1 := by simp [table, labels]
  have h1 := mul_le_of_sqrt (hn _ _) (hn _ _) (mul_nonneg (hn _ _) (hn _ _))
    (mul_nonneg (hn _ _) (hn _ _)) he
  rw [h0, mul_one] at h1
  simpa [Growth.table_pair h.stationary] using h1

/-- Two double legs and two ordinary ones, divided by the pair of the double ones. -/
theorem six_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hE : Growth.Exchange i j ν)
    (x t u v : Site) : table i j ν {x, x, v} {u, t, t} * charge i j 1 ν (t - x) ≤
      2 * (triple i j ν x u t * triple i j ν t v x +
        charge i j 2 ν (t - x) * table i j ν {v, x} {u, t}) := by
  have hn (P M : Multiset Site) := Growth.Chain.table_nonneg (i := i) (j := j) hij h P M
  have he := hE.cross {x} {t} x v u t
  have h1 := mul_le_of_sqrt (hn _ _) (hn _ _) (mul_nonneg (hn _ _) (hn _ _))
    (mul_nonneg (hn _ _) (hn _ _)) he
  have e1 : (x ::ₘ v ::ₘ {x} : Multiset Site) = {x, x, v} := by
    rw [Multiset.cons_swap]; simp only [Multiset.insert_eq_cons]; rw [Multiset.cons_swap]
    congr 1; rw [← Multiset.singleton_add, add_comm, Multiset.singleton_add]
  rw [Growth.table_pair h.stationary, e1] at h1
  have e2 : triple i j ν t v x = table i j ν (v ::ₘ {x}) (t ::ₘ {t}) := by
    rw [triple, Growth.table_flip]; rfl
  have e3 : charge i j 2 ν (t - x) = table i j ν (x ::ₘ {x}) (t ::ₘ {t}) :=
    (Growth.table_double h.stationary x t).symm
  rw [e2, e3]
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
