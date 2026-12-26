module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Radial
import Mathlib.Tactic

/-! The time derivative includes motion of every radius. A single jointly
differentiable logarithmic chart accounts for the whole chain rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Filter
open Leaf (Side Bond partialD)
open scoped Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E) (q : Base N V E)

def chartRate (s : ℝ) (x : Space E) (e : Bond E) :=
  speed G q s x e.1 / G.T q s x true e.1 - if e.2 then 0 else 1/s

variable {s : ℝ} {x : Space E} (hs : 0 < s) (hT : Leaf.Pos (G.T q s x true))

include hs hT

theorem time_chart : HasDerivAt (fun r => chart G q (r,x)) (chartRate G q s x) s := by
  refine hasDerivAt_pi.mpr fun e => ?_
  have hd := (time_radius G q (hT e.1)).log (hT e.1).ne'
  unfold chart chartRate
  refine hd.sub ?_
  split
  · exact hasDerivAt_const _ _
  simpa only [one_div] using Real.hasDerivAt_log hs.ne'

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem temporal (t : E → ℝ) :
    let T := G.T q s x true
    Ito.dt (pressure G t q) s x = ∑ i, (-Leaf.central G.u G.v (G.amp q true) t s T i / s +
      speed G q s x i * partialD (angular G t q s) T i) := by
  intro T
  have hi : Inside G (q,s,x) := ⟨hs,hT⟩
  have hd := derivative_scaled (Leaf.src G.u G.v) (Leaf.dst V) (initial_nonneg G q)
    (Leaf.bias t) (time_chart G q hs hT)
  have he : ∀ᶠ r in 𝓝 s, Inside G (q,r,x) :=
    (show ContinuousAt (fun r => (q,r,x)) s by fun_prop).tendsto.eventually hi.nearby
  unfold Ito.dt
  refine (HasDerivAt.congr_of_eventuallyEq (hd.congr_deriv ?_) ?_).deriv
  · have hA : scaled (initial G q) (chart G q (s,x)) =
        Leaf.strength (G.amp q true) s (G.T q s x true) := hi.scaled_chart
    rw [hA,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    unfold T angular
    rw [Leaf.gradient _ _ (amp_nonneg G q) t hs hT i, Leaf.w, Leaf.z,
      Leaf.central_eq, Leaf.terminal_eq]
    simp only [chartRate, Leaf.k, Leaf.c, Bool.false_eq_true, ↓reduceIte]
    ring
  filter_upwards [he] with r hr
  exact congrArg (fun A => Moderate.Exchange.tableGain (Leaf.src G.u G.v) (Leaf.dst V)
    A (Leaf.bias t) 1) hr.scaled_chart.symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
