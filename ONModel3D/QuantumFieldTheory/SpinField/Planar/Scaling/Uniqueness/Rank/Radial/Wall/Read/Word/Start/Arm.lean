module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two positive test masses and the uniform arm price give a
single conditional envelope for the centered probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start

open Critical MeasureTheory Filter NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Rigid (Measured)
open NonGaussian.Threshold (twoPoint_nonneg twoPoint_neg)
open Stress.Fixed.Shell
open Critical.Interaction
open Thermal.Infrared.Correlation (bump_range)
open Thermal.Dose (arm arm_translate)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open QFTInfra.Foundation
open Thermal.Bond.Single.Outer (seed seed_windows)
open Thermal.Bond.Single.Germ
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {Q : FieldLaw 2} {u : ℕ → ℕ} {s : ℕ}

theorem envelope (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Uniqueness.Realizes ν S f u Q) :
    ∃ K > (0:ℝ), ∀ᶠ i in atTop, ∀ σ, |bounded ν hS f (h.pos i) σ| ≤ K := by
  obtain ⟨C,hC,hc⟩ := arm_bound hν hS hf hw h
  obtain ⟨A,hA,ha⟩ := budget_uniform (vanishing_reciprocal h.strict h.pos)
    seed_windows.inner.admissible
  refine ⟨4*A*C,by positivity,?_⟩
  filter_upwards [hc,h.strict.tendsto_atTop.eventually_ge_atTop 4096] with i hi hs σ
  refine (raw_cap hS ν f (h.pos i) hs hν σ).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (ha (probeUnit ν S f) i) (mul_nonneg (by norm_num) (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (show 0 ≤ 4*A by positivity))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start
end
