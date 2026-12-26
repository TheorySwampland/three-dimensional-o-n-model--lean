module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Entropy
import Mathlib.Tactic

/-! Compact support of the fixed finite mesh. Bounds on positions control
the original increment coordinates by taking consecutive differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Metric

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b K R : ℝ} {ν : Measure (World N V E m)}

structure Support (K R : ℝ) (ν : Measure (World N V E m)) : Prop where
  center : ∀ᵐ ω ∂ν, Flow.Bounded K ω.1
  path : ∀ᵐ ω ∂ν, ∀ i, Mesh.maximum ω.2 i ≤ R

def box (N : ℕ+) (V E : Type) (m : ℕ) (K R : ℝ) : Set (World N V E m) :=
  {ω | Flow.Bounded K ω.1 ∧ ∀ i, Mesh.maximum ω.2 i ≤ R}

theorem position {ω : World N V E m} (h : ∀ i, Mesh.maximum ω.2 i ≤ R) (hk : k ≤ m) (i) :
    |Mesh.X ω.2 k i| ≤ R :=
  (Mesh.abs_X_le ω.2 i hk).trans (h i)

theorem node_le (rev : Bool) (j : Fin m) : node rev j ≤ m := by
  cases rev
  · exact j.isLt.le
  exact j.isLt

theorem node_time {j : Fin (2*n)} (hb : 0 < b) (hn : 0 < n)
    (hj : j ∈ Ito.later n) (rev : Bool) : Ito.time b n (node rev j) ∈ Ito.slab b := by
  cases rev
  · exact (Ito.time_mem hb hn hj).1
  exact (Ito.time_mem hb hn hj).2

variable [Fintype V] [Fintype E]

theorem box_compact (N : ℕ+) (V E : Type) [Fintype V] [Fintype E] (m : ℕ) (K : ℝ)
    (hR : 0 ≤ R) : IsCompact (box N V E m K R) := by
  have hc := (Flow.compact_base N V E K).prod
    (isCompact_closedBall (0 : Mesh.Sample m (Index E)) (R+R))
  refine hc.of_isClosed_subset ?_ ?_
  · unfold box
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (isClosed_iInter fun i => ?_)
    · exact (Flow.compact_base N V E K).isClosed.preimage continuous_fst
    exact isClosed_le ((Mesh.continuous_maximum i).comp continuous_snd) continuous_const
  intro ω hw
  refine ⟨hw.1,?_⟩
  rw [mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (add_nonneg hR hR)).mpr fun j =>
    (pi_norm_le_iff_of_nonneg (add_nonneg hR hR)).mpr fun i => ?_
  have he : ω.2 j i = Mesh.X ω.2 (j.val+1) i - Mesh.X ω.2 j.val i := by
    rw [Mesh.X_succ, Pi.add_apply, add_sub_cancel_left]
  rw [he,Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add (position hw.2 j.isLt i)
    (position hw.2 j.isLt.le i))

namespace Support

variable (h : Support K R ν)
include h

omit [Fintype V] [Fintype E] in
theorem ae : ∀ᵐ ω ∂ν, ω ∈ box N V E m K R := h.center.and h.path

theorem integrable [IsFiniteMeasure ν] (hR : 0 ≤ R) {f : World N V E m → ℝ}
    (hf : ContinuousOn f (box N V E m K R)) : Integrable f ν := by
  rw [← Measure.restrict_eq_self_of_ae_mem h.ae]
  exact ContinuousOn.integrableOn_compact (box_compact N V E m K hR) hf

theorem pushed (hk : k ≤ m) :
    (∀ᵐ z ∂ν.map (snapshot k), Flow.Bounded K z.1) ∧
    (∀ᵐ z ∂ν.map (snapshot k), ∀ i, |z.2 i| ≤ R) := by
  have hm := (continuous_snapshot (N := N) (V := V) (E := E) (m := m) k).measurable
  constructor
  · exact (ae_map_iff hm.aemeasurable
      ((Flow.compact_base N V E K).isClosed.measurableSet.preimage measurable_fst)).mpr h.center
  rw [ae_map_iff hm.aemeasurable]
  · exact h.path.mono fun _ hp => position hp hk
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (((measurable_pi_apply i).comp measurable_snd).abs) measurable_const

end Support

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
