module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Edge
import Mathlib.MeasureTheory.Function.L2Space

/-! Measurability of the edge expansion and summation of its finite
square-integrable families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open NonGaussian.Bridge.Arm
open Thermal.Infrared.Replica.Matching (charge)
open Angular.Lattice (gap gap_one)
namespace Response

variable {I : Type} {α C : ℝ}

theorem sum_mem {X : Type} [MeasurableSpace X] {μ : Measure X} (L : List I)
    (f : I → X → ℝ) (h : ∀ j ∈ L, MemLp (f j) 2 μ) :
    MemLp (fun z => legSum L (fun j => f j z)) 2 μ := by
  induction L with
  | nil => exact MemLp.zero
  | cons j L ih =>
    exact (h j List.mem_cons_self).add (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

section Pairing

variable [DecidableEq I]

theorem edges_measurable (P N : List I) : Measurable (edges α C P N) := by
  induction P generalizing N with
  | nil => exact measurable_const
  | cons i P ih =>
    let F := fun j (z : I → Point 2) => C * gap α (z i) (z j) * edges α C P (N.erase j) z
    have he (j) : Measurable (F j) := by
      have h := continuous_radius.measurable.comp ((measurable_pi_apply i).sub
        (measurable_pi_apply j : Measurable (fun v : I → Point 2 => v j)))
      exact (measurable_const.mul (measurable_const.add (h.pow_const _))).mul (ih _)
    change Measurable (fun z => legSum N (fun j => F j z))
    suffices ∀ L : List I, Measurable (fun z => legSum L (fun j => F j z)) from this N
    intro L
    induction L with
    | nil => exact measurable_const
    | cons j L hs => exact (he j).add hs

end Pairing

variable [Fintype I]

theorem major_measurable (α C : ℝ) (q : I → Bool) : Measurable (major α C q) := by
  classical
  exact edges_measurable _ _

theorem major_nonneg (α : ℝ) (hC : 0 ≤ C) (q : I → Bool) (z : I → Point 2) :
    0 ≤ major α C q z := by
  classical
  exact edges_nonneg α hC _ _ _

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
