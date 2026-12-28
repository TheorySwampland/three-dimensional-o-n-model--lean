module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Series.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Series.Factor

/-! Assign the edges meeting the inner region to the first graph and
all other edges to the second. Gluing the separator angles preserves
the charge on each assigned edge, including loops and parallel edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Series

open StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge
open Ring.Patch (root)

variable {V E : Type} [DecidableEq V] (g : Graph V E) (U : Finset V)

def inside (e : E) : ℝ := if g.left e ∈ U ∨ g.right e ∈ U then g.coupling e else 0

def outside (e : E) : ℝ := if g.left e ∈ U ∨ g.right e ∈ U then 0 else g.coupling e

theorem inside_nonneg (e : E) : 0 ≤ inside g U e :=
  by unfold inside; split; exact g.nonneg e; exact le_rfl

theorem outside_nonneg (e : E) : 0 ≤ outside g U e :=
  by unfold outside; split; exact le_rfl; exact g.nonneg e

theorem inside_le (e : E) : inside g U e ≤ g.coupling e :=
  by unfold inside; split; exact le_rfl; exact g.nonneg e

theorem outside_le (e : E) : outside g U e ≤ g.coupling e :=
  by unfold outside; split; exact g.nonneg e; exact le_rfl

variable {U} {A B F : Finset V}
  (ha : A ⊆ U) (hb : Disjoint B (U ∪ F))
  (h : ∀ e, (g.left e ∈ U → g.right e ∈ U ∪ F) ∧ (g.right e ∈ U → g.left e ∈ U ∪ F))

include ha hb h

theorem weight [Fintype E] (z : (Node V → Circle) × (Node V → Circle)) :
    angleWeight (Ring.identify (Ring.identify g (root A B)) (wire F)).charge g.coupling 1 (glue U z) =
      angleWeight (Ring.identify g (root A F)).charge (inside g U) 1 z.1 *
        angleWeight (Ring.identify g (root F B)).charge (outside g U) 1 z.2 := by
  rw [angleWeight, angleWeight, angleWeight, ← Real.exp_add, ← Finset.sum_add_distrib]
  refine congrArg Real.exp <| Finset.sum_congr rfl fun e _ => ?_
  by_cases he : g.left e ∈ U ∨ g.right e ∈ U
  · have h₁ : g.left e ∈ U ∪ F := he.elim (Finset.mem_union_left _) (h e).2
    have h₂ : g.right e ∈ U ∪ F := he.elim (h e).1 (Finset.mem_union_left _)
    have hc : (Ring.identify (Ring.identify g (root A B)) (wire F)).charge e (glue U z) =
        (Ring.identify g (root A F)).charge e z.1 := by
      change glue U z (wire F (root A B (g.left e))) / glue U z (wire F (root A B (g.right e))) =
        z.1 (root A F (g.left e)) / z.1 (root A F (g.right e))
      rw [first_angle hb z h₁, first_angle hb z h₂, mul_div_mul_right_eq_div]
    simp only [inside, outside, ite_eq_left he, hc, zero_mul, add_zero]
  · have hc : (Ring.identify (Ring.identify g (root A B)) (wire F)).charge e (glue U z) =
        (Ring.identify g (root F B)).charge e z.2 := by
      change glue U z (wire F (root A B (g.left e))) / glue U z (wire F (root A B (g.right e))) =
        z.2 (root F B (g.left e)) / z.2 (root F B (g.right e))
      rw [second_angle ha hb z (not_or.mp he).1, second_angle ha hb z (not_or.mp he).2,
        mul_div_mul_left_eq_div]
    simp only [inside, outside, ite_eq_right he, hc, zero_mul, zero_add]

/-- The three-root character is exactly a product in the two edge restrictions. -/
theorem wired [Fintype V] [Fintype E] :
    fourier (Ring.identify (Ring.identify g (root A B)) (wire F)).charge g.coupling (across V) =
      fourier (Ring.identify g (root A F)).charge (inside g U) (pair V) *
        fourier (Ring.identify g (root F B)).charge (outside g U) (pair V) :=
  factor (preserving U) (weight g ha hb h) _ _ _ (glue_across U)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Series
