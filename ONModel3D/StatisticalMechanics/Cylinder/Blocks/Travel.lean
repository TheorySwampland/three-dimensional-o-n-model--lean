module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Gradient
import Mathlib.Tactic

/-! The fourth-moment distance of the block mean under translations, with one scalar component fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open PhaseDiagram.Periodic (blockMean continuous_blockMean)

variable {N : ℕ+} {X : Type} [AddCommGroup X] [Fintype X]
    {ρ : ProbabilityMeasure (PeriodicConfig N X)} {B : Finset X} {c : Fin N}

def travel (ρ : ProbabilityMeasure (PeriodicConfig N X)) (c : Fin N)
    (B : Finset X) (u : X) :=
  lpNorm (fun σ => blockMean B σ c - blockMean B (torusShift u σ) c) 4 ρ.toMeasure

def gap (ρ : ProbabilityMeasure (PeriodicConfig N X)) (c : Fin N) (B : Finset X) :=
  lpNorm (fun σ => blockMean B σ c - torusMean σ c) 4 ρ.toMeasure

omit [AddCommGroup X] [Fintype X] in
theorem continuous_average (c : Fin N) (B : Finset X) :
    Continuous (fun σ => blockMean B σ c) :=
  (EuclideanSpace.proj c).continuous.comp (continuous_blockMean N B)

theorem stationary (hρ : StationaryPeriod ρ) (u : X)
    {F : PeriodicConfig N X → ℝ} (hf : Continuous F) :
    lpNorm (fun σ => F (torusShift u σ)) 4 ρ.toMeasure = lpNorm F 4 ρ.toMeasure := by
  refine (pow_left_inj₀ lpNorm_nonneg lpNorm_nonneg (by decide : (4:ℕ) ≠ 0)).mp ?_
  have hc : Continuous (fun σ => F (torusShift u σ)) := hf.comp (continuous_torusShift N u)
  rw [fourth _ hc, fourth _ hf]
  exact hρ.integral_shift u (hf.pow 4)

omit [Fintype X] in
theorem travel_zero (c : Fin N) (B : Finset X) : travel ρ c B 0 = 0 := by
  have he (σ : PeriodicConfig N X) : torusShift 0 σ = σ := by ext; simp [torusShift]
  simp [travel, he]

theorem travel_add (hρ : StationaryPeriod ρ) (c : Fin N) (B : Finset X) (x y : X) :
    travel ρ c B (x+y) ≤ travel ρ c B x + travel ρ c B y := by
  have he (σ : PeriodicConfig N X) : torusShift y (torusShift x σ) = torusShift (x+y) σ := by
    ext; simp [torusShift, add_assoc]
  let F := fun σ => blockMean B σ c
  have hf : Continuous F := continuous_average c B
  refine (fourth_distance ρ.toMeasure hf (hf.comp (continuous_torusShift N x))
    (fun σ => F (torusShift (x+y) σ))).trans_eq ?_
  have hh := stationary hρ x (hf.sub (hf.comp (continuous_torusShift N y)))
  simp only [Function.comp_apply, Pi.sub_apply, he] at hh
  exact congrArg (travel ρ c B x + ·) hh

theorem travel_nsmul (hρ : StationaryPeriod ρ) (c : Fin N) (B : Finset X) (n : ℕ) (x : X) :
    travel ρ c B (n • x) ≤ n * travel ρ c B x := by
  induction n with
  | zero => simp [travel_zero]
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (travel_add hρ c B _ _).trans (add_le_add ih le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
