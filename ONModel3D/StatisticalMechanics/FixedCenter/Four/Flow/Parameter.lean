module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Smooth
import Mathlib.Tactic

/-! The uniformly bounded central data form a compact parameter space.
This includes arbitrary spin configurations and allows zero centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Metric Set

variable {N : ℕ+} {V E : Type} {b K : ℝ}

abbrev Parameter (N : ℕ+) (V E : Type) (K : ℝ) :=
  {q : Base N V E // Bounded K q}

theorem compact_base (N : ℕ+) (V E : Type) (K : ℝ) :
    IsCompact {q : Base N V E | Bounded K q} := by
  have he : {q : Base N V E | Bounded K q} =
      (univ : Set (V → Spin N)) ×ˢ {C : Center E → ℂ | ∀ l, C l ∈ closedBall 0 K} := by
    ext q
    simp [Bounded, mem_closedBall]
  rw [he]
  exact isCompact_univ.prod (isCompact_pi_infinite fun _ => isCompact_closedBall _ _)

instance compact_parameter (N : ℕ+) (V E : Type) (K : ℝ) :
    CompactSpace (Parameter N V E K) :=
  isCompact_iff_compactSpace.mp (compact_base N V E K)

def toEvent (p : Ito.Domain (Parameter N V E K) (Index E) b) : Event N V E :=
  (p.1.val, p.2.1.val, p.2.2)

theorem continuous_toEvent :
    Continuous (toEvent (N := N) (V := V) (E := E) (K := K) (b := b)) := by
  unfold toEvent
  fun_prop

variable [Fintype E] (G : Graph N V E) (hb : 0 < b) (hK : b*K ≤ 1/8)

include hb hK

theorem valid_event (p : Ito.Domain (Parameter N V E K) (Index E) b) : Valid G (toEvent p) :=
  p.1.property.valid G hb hK p.2.1.property p.2.2

theorem joint {f : Base N V E → Ito.Scalar (Index E)}
    (hf : ∀ p, Valid G p → ContinuousAt (fun z : Event N V E => f z.1 z.2.1 z.2.2) p) :
    Ito.Joint b (fun q : Parameter N V E K => f q.val) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  exact (hf _ (valid_event G hb hK p)).comp continuous_toEvent.continuousAt

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
