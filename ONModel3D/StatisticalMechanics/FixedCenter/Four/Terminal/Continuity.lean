module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Single
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Parameter

/-! Continuity of the two count means on the full space of observations.
The strength is nonnegative even where a radius vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable (G : Graph N V E)

theorem continuous_amplitude : Continuous (fun x : Snapshot N V E => G.amp x.1 true) :=
  continuous_pi fun i => ((continuous_apply (i,true)).comp (G.continuous_drift.comp continuous_fst)).norm

theorem continuous_radius (s : ℝ) :
    Continuous (fun x : Snapshot N V E => G.T x.1 s x.2 true) :=
  continuous_pi fun i => ((continuous_apply (i,true)).comp (Convert.continuous_scatter G s).snd).norm

theorem continuous_strength (s : ℝ) : Continuous (fun x : Snapshot N V E =>
    Leaf.strength (G.amp x.1 true) s (G.T x.1 s x.2 true)) := by
  refine continuous_pi fun a => ?_
  have ht := (continuous_apply a.1).comp (continuous_radius G s)
  unfold Leaf.strength
  split
  · exact ((continuous_apply a.1).comp (continuous_amplitude G)).mul ht
  · exact ht.div_const _

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t : E → ℝ) (i : Side E)

theorem continuous_reading (hs : 0 < s) (a : Leaf.Bond E) :
    Continuous (fun x : Snapshot N V E => Arrow.mean (Leaf.src G.u G.v) (Leaf.dst V)
      (Leaf.strength (G.amp x.1 true) s (G.T x.1 s x.2 true)) (Leaf.bias t) a) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact Leaf.continuousAt_mean _ _ a (continuous_strength G s).continuousAt
    (continuousAt_const (y := Leaf.bias t))
    (Leaf.strength_nonneg (fun _ => norm_nonneg _) hs (fun _ => norm_nonneg _))

theorem continuous_count (hs : 0 < s) : Continuous (count G t i s) :=
  continuous_reading G t hs (Leaf.k i)

theorem continuous_innerCount (hs : 0 < s) : Continuous (innerCount G t i s) :=
  continuous_reading G t hs (Leaf.c i)

theorem measurable_charge (hs : 0 < s) : Measurable (charge G t i s) :=
  (Lifted.measurable_gain G t hs).exp.mul (continuous_count G t i hs).rexp.measurable

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal
end
