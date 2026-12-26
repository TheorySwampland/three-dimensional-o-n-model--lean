module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Budget
import Mathlib.Tactic

/-! Translated lattice boxes and the deviation of their component sums from the global mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open Typical (cube cube_card cube_nonempty cube_inj)
open PhaseDiagram.Periodic (blockMean)

variable {N : ℕ+} {X : Type} [AddCommGroup X] [Fintype X] {p : Site →+ X} {k : ℕ}

def box [DecidableEq X] (p : Site →+ X) (i : X) (k : ℕ) : Finset X :=
  ((cube k).image p).map (Equiv.addLeft i).toEmbedding

omit [Fintype X] in
theorem box_card [DecidableEq X] (hi : Set.InjOn p (cube k : Set Site)) (i : X) :
    (box p i k).card = k^3 := by
  rw [box, card_map, card_image_of_injOn hi, cube_card]

omit [Fintype X] in
theorem sum_box [DecidableEq X] (hi : Set.InjOn p (cube k : Set Site)) (i : X) (f : X → ℝ) :
    ∑ j ∈ box p i k, f j = ∑ y ∈ cube k, f (i + p y) := by
  rw [box, sum_map, sum_image hi]
  rfl

def spread (c : Fin N) (B : Finset X) (σ : PeriodicConfig N X) : ℝ :=
  ∑ i ∈ B, ((σ i).val c - torusMean σ c)

omit [AddCommGroup X] in
theorem continuous_spread (c : Fin N) (B : Finset X) : Continuous (spread c B) := by
  exact continuous_finsetSum _ fun i _ =>
    ((EuclideanSpace.proj c).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))).sub
      ((EuclideanSpace.proj c).continuous.comp (continuous_torusMean N X))

theorem shift_mean (i : X) (σ : PeriodicConfig N X) : torusMean (torusShift i σ) = torusMean σ := by
  rw [torusMean, torusMean]
  exact congrArg ((Fintype.card X : ℝ)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.addLeft i) (fun j => (σ j).val))

omit [AddCommGroup X] in
theorem spread_eq (c : Fin N) {B : Finset X} (hB : B.Nonempty) (σ : PeriodicConfig N X) :
    spread c B σ = B.card * (blockMean B σ c - torusMean σ c) := by
  have hb : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  rw [spread, sum_sub_distrib, sum_const, nsmul_eq_mul, Typical.Sample.block_coord, mul_sub,
    ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]

theorem spread_box [DecidableEq X] (p : Site →+ X) (i : X) (k : ℕ)
    (c : Fin N) (σ : PeriodicConfig N X) :
    spread c (box p i k) σ = spread c ((cube k).image p) (torusShift i σ) := by
  rw [spread, box, sum_map, spread, shift_mean]
  rfl

theorem spread_univ (c : Fin N) (σ : PeriodicConfig N X) : spread c univ σ = 0 := by
  rw [spread_eq c univ_nonempty, blockMean, torusMean, card_univ, sub_self, mul_zero]

omit [AddCommGroup X] in
theorem spread_norm (c : Fin N) {B : Finset X} (hB : B.Nonempty)
    (ρ : ProbabilityMeasure (PeriodicConfig N X)) :
    lpNorm (spread c B) 4 ρ.toMeasure = (B.card : ℝ) * gap ρ c B := by
  rw [show spread c B = (fun σ => B.card * (blockMean B σ c - torusMean σ c))
    from funext (spread_eq c hB), lpNorm_fun_natCast_mul]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
