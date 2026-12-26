module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Parameter
import Mathlib.Tactic

/-! All hypotheses of the uniform discrete calculus hold on the compact
set of bounded centers and the closed time slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Metric

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (t : E → ℝ) {b K : ℝ}

theorem compactFamily (hb : 0 < b) (hK : b*K ≤ 1/8) :
    Ito.CompactFamily b (fun q : Parameter N V E K => cutPressure G t q.val)
      (fun q => cutField G t q.val) where
  space q _ hs := smooth_pressure G t (q.property.valid G hb hK hs)
  field q _ hs := smooth_field G t (q.property.valid G hb hK hs)
  temporal q _ hs x :=
    ((q.property.valid G hb hK hs x).pressure_regular t).time.differentiableAt
  temporalField q _ hs x j :=
    ((q.property.valid G hb hK hs x).field_regular t j).time.differentiableAt
  support := by
    refine ⟨closedBall 0 (1/4),isCompact_closedBall _ _,fun q s _ x hx => ?_⟩
    rw [mem_closedBall,dist_zero_right,not_le] at hx
    exact support G t q.val s hx.le
  time := joint G hb hK (f := fun q => Ito.dt (cutPressure G t q))
    (fun _ hp => (hp.pressure_regular t).cont_time)
  value j := joint G hb hK (f := fun q => Ito.component (cutField G t q) j)
    (fun _ hp => (hp.field_regular t j).cont)
  speed j := joint G hb hK (f := fun q => Ito.dt (Ito.component (cutField G t q) j))
    (fun _ hp => (hp.field_regular t j).cont_time)
  second j k := joint G hb hK (f := fun q s x => Ito.hess (cutPressure G t q) s x j k)
    (fun _ hp => (hp.gradient_regular t j).cont_space k)
  first j k := joint G hb hK (f := fun q s x => Ito.jac (cutField G t q) s x j k)
    (fun _ hp => (hp.field_regular t j).cont_space k)

theorem regular (hb : 0 < b) (hK : b*K ≤ 1/8) :
    Ito.Regular b (fun q : Parameter N V E K => cutPressure G t q.val)
      (fun q => cutField G t q.val) :=
  (compactFamily G t hb hK).regular hb

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
