module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity.Bound

/-! The four coefficients depend on the radial record. Absolute radii give a nonnegative measurable extension of the coefficients to all profiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity

open Finset MeasureTheory Real
open Four.Stream (Graph Base Snapshot Profile Table)
open Rotation (turn snapshot rate U W)
open PhaseDiagram
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

theorem continuous_size (p l : Bool) : Continuous (size G p l) := by
  refine continuous_pi fun i => ?_
  cases p
  · exact ((continuous_apply _).comp continuous_fst.snd).abs
  exact ((G.continuous_A _ _).comp continuous_fst.fst).norm

theorem continuous_amp : Continuous (amp G) :=
  continuous_pi fun i => ((continuous_apply i).comp (continuous_size G true true)).mul
    ((continuous_apply i).comp (continuous_size G false true))

theorem continuous_length : Continuous (length (N := N) (V := V) (E := E)) :=
  continuous_pi fun i => ((continuous_apply (i,true)).comp continuous_snd).abs

theorem size_nonneg (p l : Bool) (r : Profile N V E) (i : Side E) :
    0 ≤ size G p l r i := by
  cases p
  · exact abs_nonneg _
  exact norm_nonneg _

theorem amp_nonneg (r : Profile N V E) : 0 ≤ amp G r :=
  fun _ => mul_nonneg (size_nonneg G _ _ _ _) (size_nonneg G _ _ _ _)

theorem length_nonneg (r : Profile N V E) : 0 ≤ length r :=
  fun _ => abs_nonneg _

theorem continuous_strength (s : ℝ) :
    Continuous (fun r => Leaf.strength (amp G r) s (length r)) := by
  refine continuous_pi fun e => ?_
  have h := (continuous_apply e.1).comp (continuous_length (N := N) (V := V))
  unfold Leaf.strength
  split
  · exact ((continuous_apply _).comp (continuous_amp G)).mul h
  exact h.div_const _

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (t : E → ℝ) {s : ℝ}

theorem continuous_K (hs : 0 < s) (i : Side E) :
    Continuous (fun r => Leaf.K G.u G.v (amp G r) t s (length r) i) :=
  continuous_iff_continuousAt.mpr fun r =>
    Leaf.continuousAt_mean (Leaf.src G.u G.v) (Leaf.dst V) (Leaf.k i)
      (continuous_strength G s).continuousAt (continuousAt_const (y := Leaf.bias t))
      (Leaf.strength_nonneg (amp_nonneg G r) hs (length_nonneg r))

theorem continuous_C (hs : 0 < s) (i : Side E) :
    Continuous (fun r => Leaf.C G.u G.v (amp G r) t s (length r) i) :=
  continuous_iff_continuousAt.mpr fun r =>
    Leaf.continuousAt_mean (Leaf.src G.u G.v) (Leaf.dst V) (Leaf.c i)
      (continuous_strength G s).continuousAt (continuousAt_const (y := Leaf.bias t))
      (Leaf.strength_nonneg (amp_nonneg G r) hs (length_nonneg r))

theorem measurable_weight (hs : 0 < s) (p k : Bool) : Measurable (weight G t s p k) := by
  refine Measurable.of_eval fun i => ?_
  have hu : Measurable (fun r => Leaf.terminal G.u G.v (amp G r) t s (length r) i) :=
    ((continuous_K G t hs i).sub (continuous_K G 0 hs i)).measurable
  have hw : Measurable (fun r => Leaf.central G.u G.v (amp G r) t s (length r) i) :=
    ((continuous_C G t hs i).sub (continuous_C G 0 hs i)).measurable
  have hr (p l) := ((continuous_apply i).comp (continuous_size G p l)).measurable
  have ht := ((continuous_apply i).comp (continuous_length (N := N) (V := V))).measurable
  cases k
  · exact hu.mul ((hr p false).div (hr p true))
  exact (measurable_const.mul ((hu.add hw).div ht)).mul ((hr p false).mul (hr (!p) true))

theorem measurable_coeff (hs : 0 < s) (p k : Bool) : Measurable (coeff G t s p k) := by
  have he : coeff G t s p k = weight G t s p k ∘ View.record G s :=
    funext fun x => funext fun i => (weight_record G t s p k x i).symm
  rw [he]
  exact (measurable_weight G t hs p k).comp (View.continuous_record G s).measurable

theorem weight_nonneg (hs : 0 < s) (p k : Bool) (r : Profile N V E) (i : Side E) :
    0 ≤ weight G t s p k r i := by
  have hu := Leaf.terminal_nonneg G.u G.v (amp_nonneg G r) t hs (length_nonneg r) i
  have hw := Leaf.central_nonneg G.u G.v (amp_nonneg G r) t hs (length_nonneg r) i
  cases k
  · exact mul_nonneg hu (div_nonneg (size_nonneg G _ _ _ _) (size_nonneg G _ _ _ _))
  exact mul_nonneg (mul_nonneg hs.le (div_nonneg (add_nonneg hu hw) (length_nonneg _ _)))
    (mul_nonneg (size_nonneg G _ _ _ _) (size_nonneg G _ _ _ _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity
end
