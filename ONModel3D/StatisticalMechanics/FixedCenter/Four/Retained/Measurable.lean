module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained.Error

/-! The truncation and its weighted square are measurable functions of the radial record. The exceptional set is expressed directly in the sample coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained

open Finset MeasureTheory Real
open Four.Stream (Graph Base Snapshot Profile Table)
open Rotation (rate U W)
open Velocity (radius)
open Word (floorSize)
open PhaseDiagram
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

theorem continuous_radius (p l : Bool) (i : Side E) :
    Continuous (fun x => radius G p l x i) := by
  cases p
  · exact ((continuous_apply _).comp continuous_fst.snd).norm
  exact ((G.continuous_A _ _).comp continuous_fst.fst).norm

theorem continuous_divisor (p k : Bool) (t : ℝ) (i : Side E) :
    Continuous (fun x => Word.divisor G p k t x i) := by
  cases k
  · exact (continuous_radius G p true i).max continuous_const
  exact continuous_const

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (u : E → ℝ) {t b s K : ℝ} {x : Snapshot N V E} {i : Side E}

theorem measurable_J (t b : ℝ) (hs : 0 < s) (i : Side E) :
    MeasurableSet {x | J G u t b s x i} := by
  have hr (p : Bool) := (continuous_radius G p true i).measurable
  exact (measurableSet_lt measurable_const (Swing.continuous_U G u hs i).measurable).union
    ((measurableSet_lt (hr true) measurable_const).union
      (measurableSet_lt (hr false) measurable_const))

theorem measurable_flag (t b : ℝ) (hs : 0 < s) (i : Side E) :
    MeasurableSet {r | flag G u t b s r i} := by
  have hu : Measurable (fun r =>
      Leaf.terminal G.u G.v (Velocity.amp G r) u s (Velocity.length r) i) :=
    ((Velocity.continuous_K G u hs i).sub (Velocity.continuous_K G 0 hs i)).measurable
  have hr (p : Bool) := ((continuous_apply i).comp (Velocity.continuous_size G p true)).measurable
  exact (measurableSet_lt measurable_const hu).union
    ((measurableSet_lt (hr true) measurable_const).union
      (measurableSet_lt (hr false) measurable_const))

theorem measurable_cutoff (t b : ℝ) (hs : 0 < s) (p k : Bool) :
    Measurable (cutoff G u t b s p k) :=
  Measurable.of_eval fun i => Measurable.ite (measurable_flag G u t b hs i) measurable_const
    ((measurable_pi_apply i).comp (Velocity.measurable_weight G u hs p k))

theorem measurable_square (t b : ℝ) (hs : 0 < s) (p k : Bool) :
    Measurable (Word.square G s t p k (cutoff G u t b s p k)) := by
  have hw := (measurable_cutoff G u t b hs p k).comp (View.continuous_record G s).measurable
  exact Finset.measurable_sum _ fun i _ => ((continuous_divisor G p k t i).measurable.mul
    ((measurable_pi_apply i).comp hw)).pow_const 2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained
end
