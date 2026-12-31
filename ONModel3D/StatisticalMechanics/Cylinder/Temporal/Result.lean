module

public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Layer
public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Central
public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Law
import Mathlib.Tactic

/-! Joint convergence of the real layer difference and all modes in
a fixed finite transverse set at the lower end of the field window.
The widths run through all even positive integers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Filter MeasureTheory
open Shape (Box Frequency fundamental residue phase reading widths)
open Mehler (Label)
open Reading (Pair Full)
open scoped ComplexConjugate Topology InnerProductSpace
variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} [NeZero M] {β ρ m A δ t : ℝ}
open Shape (mode ensemble spectrum)
open Excess (lower)

variable {a : ℝ}
attribute [local instance] Reading.borel_full

variable (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m)
    (hA : 0 < A) (hrel : ρ*A = m^2) (hd : 0 < δ) (hu : δ < 1/32) (ha : δ < a/16)
    (hp : Shape.Power N β ρ m M δ a) (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M)
include hN hβ hρ hm hA hrel hd hu ha hp hr hR hM

theorem characteristic (c : Full N S) :
    Tendsto (fun L => ∫ σ, Characteristic.test c (record S m A r σ)
      ∂ensemble N L β ρ m M (lower δ L)) widths
      (𝓝 (Real.exp (-Characteristic.variance ρ r R c/2) : ℂ)) := by
  rw [Complex.ofReal_exp]
  push_cast
  refine (full_limit hN hβ hρ hm hA hrel hd hu ha hp hr hR hM c).congr' ?_
  filter_upwards [Shape.even] with L hL
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [packet_eq hL,Characteristic.test,mul_comm]

theorem weak (S : Finset Label) :
    Tendsto (fun L : ℕ+ => ProbabilityMeasure.map
      ⟨ensemble N L β ρ m M (lower δ L),inferInstance⟩
      (record (M := M) S m A r)) widths (𝓝 (Characteristic.law N S ρ hr hR)) := by
  have : IsCountablyGenerated widths := by unfold widths; infer_instance
  refine Characteristic.weak_law hρ hr hR fun c => ?_
  refine (characteristic hN hβ hρ hm hA hrel hd hu ha hp hr hR hM c).congr fun L => ?_
  exact (integral_map (continuous_record N L S m A r M).measurable.aemeasurable
    (Characteristic.continuous_test c).measurable.aestronglyMeasurable).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end
