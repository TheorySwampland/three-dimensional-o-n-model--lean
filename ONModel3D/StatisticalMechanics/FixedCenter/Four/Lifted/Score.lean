module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.Node

/-! The single-time log tilt as a measurable function of the scene.
It reads only the radial profile when written in absolute angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted

open Finset MeasureTheory PhaseDiagram Four.Stream
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

theorem continuous_still : Continuous (Film.still (N := N) (V := V) (E := E)) :=
  continuous_fst.prodMk (continuous_pi fun i => continuous_pi fun _ =>
    (continuous_apply i).comp continuous_snd)

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

def score (s : ℝ) (x : Scene N V E) := Real.log (G.ratio s t (Film.still x))

theorem measurable_score (s : ℝ) : Measurable (score G t s) :=
  ((measurable_ratio G t 1 s).comp continuous_still.measurable).log

theorem score_shot (hs : 0 < s) {p : Profile N V E} (hp : Positive p) (θ : Table V E → Circle) :
    score G t s (G.shot p θ) = Leaf.gain G.u G.v (G.α p true) t s (fun i => p.2 (i,true)) := by
  rw [score, ← Film.film_single, Film.ratio_single G hs hp, Real.log_exp]

theorem score_scatter (hs : 0 < s) (x : Snapshot N V E) :
    score G t s (G.scatter s x) = G.gain t s x := by
  rw [score, Film.ratio_still G hs, Real.log_exp]
  rfl

theorem measurable_gain (hs : 0 < s) : Measurable (G.gain t s) := by
  rw [← show score G t s ∘ G.scatter s = G.gain t s from funext (score_scatter G t hs)]
  exact (measurable_score G t s).comp (Convert.continuous_scatter G s).measurable

theorem exp_gain (hs : 0 < s) (x : Snapshot N V E) :
    Real.exp (G.gain t s x) = G.ratio s t (Film.still (G.scatter s x)) :=
  (Film.ratio_still G hs t (G.scatter s x)).symm

theorem gain_nonneg (hs : 0 < s) (x : Snapshot N V E) : 0 ≤ G.gain t s x := by
  rw [← score_scatter G t hs]
  exact Real.log_nonneg (ratio_one G t hs _)

theorem exp_gain_sq (hs : 0 < s) (x : Snapshot N V E) :
    Real.exp (G.gain t s x) ^ 2 ≤ Real.exp (G.gain (fun e => 2*t e) s x) := by
  rw [exp_gain G t hs, exp_gain G _ hs]
  exact ratio_sq G t hs _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted
end
