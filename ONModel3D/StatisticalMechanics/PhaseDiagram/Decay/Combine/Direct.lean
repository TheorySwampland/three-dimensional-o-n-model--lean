module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Segment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Still
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Interval
import Mathlib.Tactic.Linarith

/-! The combination with the scales cut at the defect instead of at the second charge.
Neither the monotonicity of the normalized second charge, nor its change over one
scale, nor the defect of a halving is needed. The second charge enters only through
`Constant`, on intervals where the defect of all inner sources is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical (susceptibility susceptibility_pos slidingConstant_pos)
open Threshold (BoundaryState)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The outputs needed when the scales are cut at the defect. -/
structure Direct (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  interval : Interval i j ν
  step : Step i j ν
  touch : Touch i j ν
  onward : ∃ a b C₀ : ℝ, 0 < a ∧ a < b ∧ ∀ C, C₀ ≤ C → Onward i j ν a b C

/-- The intervals and the steps come from summable/triangle.md, and the comparison of
the arm masses from reconnect/backward.md on intervals of constant second charge. -/
theorem Direct.of_constant (h : BoundaryState β ν) (hij : i ≠ j) (hS : Triangle.PairSeam i j ν)
    (hh : Ratio.Hilbert i j ν) (ht : Touch i j ν) (hc : Constant i j ν)
    (hb : ∃ a b C₀ : ℝ, 0 < a ∧ a < b ∧ ∀ C, C₀ ≤ C → Backward i j ν a b C) : Direct i j ν := by
  obtain ⟨μ, e, hμ, -, hs, -⟩ := Triangle.exists_cost h hij hS
  obtain ⟨a, b, C₀, ha, hab, hb⟩ := hb
  exact ⟨Triangle.interval h hij hS hh, ⟨μ, hμ.summable, hs⟩, ht,
    a, b, C₀, ha, hab, fun C hC => onward_of_constant hc (hb C hC)⟩

theorem not_quadratic_direct (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Quadratic ν) (out : Direct i j ν) : False := by
  obtain ⟨a, b, C₀, ha, hab, hB⟩ := out.onward
  obtain ⟨C₁, hC₁, hS⟩ := exists_shell h hij (Frame.newtonian hN h hij hq) ha hab
  let C := max C₀ C₁
  have hC : 0 < C := hC₁.trans_le (le_max_right _ _)
  have hs : ∀ᶠ n : ℕ in atTop, ∃ w, IsShell i j ν a b C (2 ^ n) w :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (hS C (le_max_right _ _))
  obtain ⟨D, sD, contact⟩ := exists_contact h hij (Frame.amplitude hN h hij hq)
    (Fourth.summable_deficit h hij) out.touch hC hs
  have hp := Product.positive hij h
  obtain ⟨μ, hμ, sμ, segment⟩ := segment_of_interval hp out.step out.interval
  obtain ⟨κ, hκ, M, n₀, K, hK, cross⟩ := hB C (le_max_left _ _)
  refine false_of_segment (P := Still i j ν (κ / 2)) (P' := Still i j ν κ)
    (hs.mono fun n hn => floor_pos h hij hn) hμ sμ (still_refl (half_pos hκ).le)
    (segment (κ / 2) (half_pos hκ)) (fun M' => ?_) ⟨M, n₀, K, hK, cross⟩ sD contact
  obtain ⟨j₀, hj⟩ := still_extend hp out.step (half_pos hκ) M'
  exact ⟨j₀, fun m hm n hn hs k _ hk => (hj m hm n hn hs).mono (by linarith) hk⟩

/-- The susceptibility is subquadratic. -/
theorem subquadratic_direct (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (out : Quadratic ν → Direct i j ν) :
    Tendsto (fun n : ℕ => susceptibility ν n / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  by_contra hn
  have hq : Quadratic ν := Stiffness.quadratic_of_not_tendsto slidingConstant_pos
    (fun n => (susceptibility_pos (fun x => (h.point x).1) n).le) h.scale hn
  exact not_quadratic_direct hN h hij hq (out hq)

/-- On every axis the two-point function is `o(1/R)`. -/
theorem axial_decay_direct (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (out : Quadratic ν → Direct i j ν) (k : Fin 3) :
    Tendsto (fun R : ℕ => (R : ℝ) * spinTwoPoint ν (Pi.single k (R : ℤ))) atTop (𝓝 0) := by
  obtain ⟨hr, hs, hp⟩ := Growth.reflected h
  exact Stiffness.axial_decay_of_subquadratic hr hs hp.twoPoint_nonneg
    (subquadratic_direct hN h hij out) k

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine
end
