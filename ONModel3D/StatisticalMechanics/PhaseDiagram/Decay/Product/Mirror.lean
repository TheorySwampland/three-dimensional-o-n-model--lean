module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Passage
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Signal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Charge

/-! One double label and two ordinary labels beyond a coordinate or diagonal plane,
large-charge/tensorhardy.md, and the ordinary four-label bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open MeasureTheory
open Threshold (BoundaryState)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The square roots of the four-label comparison removed. -/
theorem le_of_sqrt {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : √a ≤ √b + √c) : a ≤ 2 * b + 2 * c := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg a) h 2
  rw [Real.sq_sqrt ha] at hs
  nlinarith [Real.sq_sqrt hb, Real.sq_sqrt hc, sq_nonneg (√b - √c)]

theorem nonneg (hij : i ≠ j) (h : BoundaryState β ν) (P M : Multiset Site) :
    0 ≤ Growth.table i j ν P M := Growth.Chain.table_nonneg hij h P M

/-- Two positive and two negative labels without background. -/
theorem table_four_le (hij : i ≠ j) (h : BoundaryState β ν) (a b c d : Site) :
    Growth.table i j ν {a, b} {c, d} ≤
      2 * (charge i j 1 ν (c - a) * charge i j 1 ν (d - b)) +
        2 * (charge i j 1 ν (d - a) * charge i j 1 ν (c - b)) := by
  have hc := (cross hij h 0 0 a b c d).1
  have hn := nonneg hij h
  rw [Growth.table_zero, mul_one] at hc
  have := le_of_sqrt (hn _ _) (mul_nonneg (hn _ _) (hn _ _)) (mul_nonneg (hn _ _) (hn _ _)) hc
  simpa only [← Growth.table_pair (i := i) (j := j) h.stationary] using! this

/-- One double label and two labels beyond a plane. -/
theorem triple_sq_le (hij : i ≠ j) (h : BoundaryState β ν) (n : Normal) {m : ℤ} (hm : 0 ≤ m)
    {u v : Site} (hu : m ≤ n.ht u) (hv : m ≤ n.ht v) :
    Growth.triple i j ν 0 u v ^ 2 ≤ charge i j 2 ν (m • n.v) *
      (2 * (charge i j 1 ν ((m - n.ht u) • n.v) * charge i j 1 ν ((m - n.ht v) • n.v)) +
        2 * (charge i j 1 ν (n.mirror m v - u) * charge i j 1 ν (n.mirror m u - v))) := by
  have hs := Growth.table_mirror (P := 0) (M := {u, v}) (P' := 0) (M' := {0, 0}) h hij n
    (le_refl m) (by simp) (by simp) (by simpa using ⟨hu, hv⟩) (by simpa using hm)
  have h0 : n.mirror m 0 = m • n.v := by simp [Normal.mirror]
  have hd (x : Site) : n.mirror m x - x = (m - n.ht x) • n.v := by simp [Normal.mirror]
  simp only [Multiset.map_zero, add_zero, zero_add, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, h0] at hs
  simp only [← Multiset.insert_eq_cons] at hs
  rw [Growth.table_flip i j ν {m • n.v, m • n.v}, Growth.table_double h.stationary, sub_zero,
    Growth.table_flip i j ν {n.mirror m u, n.mirror m v} {u, v}, mul_comm] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · have hf := table_four_le hij h u v (n.mirror m u) (n.mirror m v)
    rwa [hd, hd] at hf
  · rw [← sub_zero (m • n.v), ← Growth.table_double h.stationary]
    exact nonneg hij h _ _

/-- The triangle inequality for a third label of the same sign. -/
theorem triangle (hij : i ≠ j) (h : BoundaryState β ν) (x u v y : Site) :
    charge i j 1 ν (y - x) * Growth.triple i j ν x u v ≤
      2 * (charge i j 1 ν (v - x) * Growth.triple i j ν x u y) +
        2 * (charge i j 1 ν (u - x) * Growth.triple i j ν x v y) := by
  have hs := slide hij h 0 {x} u v x y
  have hn := nonneg hij h
  have := le_of_sqrt (mul_nonneg (hn _ _) (hn _ _)) (mul_nonneg (hn _ _) (hn _ _))
    (mul_nonneg (hn _ _) (hn _ _)) hs
  have ho (z : Site) : Growth.table i j ν (z ::ₘ 0) {x} = charge i j 1 ν (z - x) := by
    rw [Growth.table_flip]
    exact Growth.table_pair h.stationary x z
  have ht (z w : Site) : Growth.table i j ν (z ::ₘ w ::ₘ 0) (x ::ₘ {x}) =
      Growth.triple i j ν x z w := by
    rw [Growth.table_flip]
    rfl
  simp only [ho, ht] at this
  linarith only [this]

theorem triple_comm (x u v : Site) : Growth.triple i j ν x u v = Growth.triple i j ν x v u := by
  rw [Growth.triple, Growth.triple, Multiset.pair_comm u v]

/-- The point reflection. -/
theorem triple_neg (h : BoundaryState β ν) (u v : Site) :
    Growth.triple i j ν 0 (-u) (-v) = Growth.triple i j ν 0 u v := by
  have hs := Growth.table_symm (i := i) (j := j) h 1 (ε := fun _ => -1) (fun _ => .inr rfl)
    {0, 0} {u, v}
  have he (x : Site) : QFTInfra.LatticeMaximalCorrelation.signedPermutation 1
      (fun _ => -1) x = -x := by
    funext k
    simp [QFTInfra.LatticeMaximalCorrelation.signedPermutation]
  simpa [Growth.triple, he] using hs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
