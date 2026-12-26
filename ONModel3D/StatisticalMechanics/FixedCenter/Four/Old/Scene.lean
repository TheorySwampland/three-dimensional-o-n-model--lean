module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Old.Definition

/-! The conditional terminal count is a continuous scene reading.
At a fixed profile it does not depend on the chosen frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ β B K : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (i : Side E)

variable [DecidableEq V] [DecidableEq E]

def reading (s : ℝ) (z : Scene N V E) :=
  Leaf.K G.u G.v (G.amp z.1 true) t s (fun l => ‖z.2 (l,true)‖) i

theorem continuous_reading (hs : 0 < s) : Continuous (reading G t i s) := by
  let J (z : Scene N V E) :=
    Leaf.strength (G.amp z.1 true) s (fun l => ‖z.2 (l,true)‖)
  have hj : Continuous J := by
    refine continuous_pi fun a => ?_
    have ht : Continuous (fun z : Scene N V E => ‖z.2 (a.1,true)‖) :=
      ((continuous_apply _).comp continuous_snd).norm
    unfold J Leaf.strength
    split
    · exact ((continuous_apply _).comp (G.continuous_drift.comp continuous_fst)).norm.mul ht
    · exact ht.div_const _
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact Leaf.continuousAt_mean (Leaf.src G.u G.v) (Leaf.dst V) (Leaf.k i) hj.continuousAt
    (continuousAt_const (y := Leaf.bias t))
    (Leaf.strength_nonneg (fun _ => norm_nonneg _) hs (fun _ => norm_nonneg _))

theorem reading_shot (s : ℝ) {p : Profile N V E} (hp : Positive p) (θ : Table V E → Circle) :
    reading G t i s (G.shot p θ) =
      Leaf.K G.u G.v (G.α p true) t s (fun l => p.2 (l,true)) i := by
  have ha : G.amp (G.shot p θ).1 true = G.α p true := by
    funext l
    have h := Film.amp_film G (Film.supported_single hp) (Film.angles θ) true l
    rw [Film.film_single] at h
    exact h
  have ht (j : Branch E) : ‖(G.shot p θ).2 j‖ = p.2 j := by
    simp [Graph.shot, abs_of_pos (hp.2 j)]
  simp only [reading, ha, ht]

theorem reading_scatter (s : ℝ) (x : Snapshot N V E) :
    reading G t i s (G.scatter s x) = Terminal.count G t i s x := rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old
end
