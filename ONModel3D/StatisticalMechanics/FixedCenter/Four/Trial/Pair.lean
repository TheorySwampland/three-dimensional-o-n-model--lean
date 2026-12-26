module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Gradient

/-! Use the derivative on the active set and leave all other rows unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

variable [DecidableEq C] {D : Data (Vertex T) C} {h K : ℝ} {d : Index T R m}

namespace Field

variable (B : Field V)

theorem current_eq (hV : V.Valid) (hD : D.Valid) (ω : Tape T R) (d : Index T R m) :
    B.current D ω d =
      ∫ z, D.mag ((V.scheme ω).coord d).1 z * B.w ω d z * V.gradient ω d z ∂D.law := by
  have he := hD.pair ((Test.Valid.smooth_base V ((V.scheme ω).coord d)).add
    (Smooth.sum Finset.univ (fun i _ => hV.smooth_applied ω d i))) ((B.adm ω).smooth d)
  refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) he
  by_cases hz : z ∈ (V.scheme ω).act d
  · refine congrArg (· * B.term D ω d z) (congrArg (V.target z + ·) ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : start i 0 ≤ d
    · simp [Test.applied,Test.delta,Test.live,hi,hz,Set.indicator]
    · simp [Test.applied,Test.live,hi,Set.indicator]
  · simp [term,Data.flux,(B.adm ω).vanish d z hz]

theorem step (hV : V.Valid) (hD : D.Valid) (ω : Tape T R) (d : Index T R m)
    (g : Sample T C → ℝ) (he : ∀ z ∈ (V.scheme ω).act d, V.gradient ω d z = g z) :
    B.current D ω d =
      ∫ z, D.mag ((V.scheme ω).coord d).1 z * B.w ω d z * g z ∂D.law := by
  rw [B.current_eq hV hD]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases hz : z ∈ (V.scheme ω).act d
  · simp only [he z hz]
  · simp [(B.adm ω).vanish d z hz]

end Field

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
