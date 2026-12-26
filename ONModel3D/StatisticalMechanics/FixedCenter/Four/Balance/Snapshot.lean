module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Support
import Mathlib.Tactic

/-! Local regularity on the snapshot box. The bound on the final count
cost is allowed to depend on the entire fixed finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Metric
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {b K R s : ℝ} {m k : ℕ}

def region (N : ℕ+) (V E : Type) (K R : ℝ) : Set (Snapshot N V E) :=
  {z | Flow.Bounded K z.1 ∧ ∀ i, |z.2 i| ≤ R}

theorem snapshot_mem {ω : World N V E m} (h : ω ∈ box N V E m K R) (hk : k ≤ m) :
    now ω k ∈ region N V E K R := ⟨h.1,position h.2 hk⟩

variable (w : Difference.Window b K R) (G : Graph N V E)

include w

theorem inside {z : Snapshot N V E} (hs : s ∈ Ito.slab b) (hz : z ∈ region N V E K R) :
    Flow.Inside G (z.1,s,z.2) :=
  ⟨w.pos hs,Difference.pos_of_box G (w.box G hs hz.1 hz.2)⟩

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (a : E → ℝ)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem compact_region (N : ℕ+) (V E : Type) [Fintype E] : IsCompact (region N V E K R) := by
  have he : region N V E K R =
      {q : Base N V E | Flow.Bounded K q} ×ˢ closedBall 0 R := by
    ext z
    simp only [region,Set.mem_ofPred_eq,Set.mem_prod,mem_closedBall,dist_zero_right,
      pi_norm_le_iff_of_nonneg w.hR,Real.norm_eq_abs]
  rw [he]
  exact (Flow.compact_base N V E K).prod (isCompact_closedBall _ _)

theorem continuous_gain (hs : s ∈ Ito.slab b) :
    ContinuousOn (G.gain a s) (region N V E K R) := by
  intro z hz
  exact (((inside w G hs hz).regular_pressure a).cont.comp
    (f := fun y : Snapshot N V E => (y.1,s,y.2)) (by fun_prop)).continuousWithinAt

omit [DecidableEq V] [DecidableEq E] in
theorem gain_nonneg {z : Snapshot N V E} (hs : s ∈ Ito.slab b)
    (hz : z ∈ region N V E K R) : 0 ≤ G.gain a s z :=
  Leaf.gain_nonneg _ _ (Flow.amp_nonneg G z.1) a (w.pos hs) (inside w G hs hz).2.nonneg

theorem continuous_field (hs : s ∈ Ito.slab b) (rev : Bool) (j : Index E) :
    ContinuousOn (fun z => field G a rev s z j) (region N V E K R) := by
  intro z hz
  have hi := inside w G hs hz
  cases rev
  · exact ((hi.regular_forward a j).cont.comp (f := fun y : Snapshot N V E =>
      (y.1,s,y.2)) (by fun_prop)).continuousWithinAt
  exact ((hi.regular_backward a j).cont.comp (f := fun y : Snapshot N V E =>
    (y.1,s,y.2)) (by fun_prop)).continuousWithinAt

theorem continuous_cost (hs : s ∈ Ito.slab b) :
    ContinuousOn (fun z => ∑ i, Difference.cost G a b s z i) (region N V E K R) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hu := (Difference.continuous_terminal G a (w.pos hs) i).comp (View.continuous_record G s)
  refine (hu.mul (hu.min (continuous_const (y := b⁻¹)))).continuousOn.congr fun z hz => ?_
  simp only [Difference.cost,Pi.mul_apply,Function.comp_apply,
    Difference.terminal_record G a (w.box G hs hz.1 hz.2) i]

theorem cost_nonneg {z : Snapshot N V E} (hs : s ∈ Ito.slab b)
    (hz : z ∈ region N V E K R) (i : Side E) : 0 ≤ Difference.cost G a b s z i := by
  obtain ⟨h₁,h₂⟩ := Difference.slope_order G a (w.pos hs) (w.product hs) hz.1
    (w.box G hs hz.1 hz.2) i
  have hu := h₁.trans h₂
  exact mul_nonneg hu (le_min hu (inv_nonneg.mpr w.hb.le))

theorem last_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ region N V E K R,
      (∑ i, Difference.cost G a b b z i) ≤ M := by
  have hs : b ∈ Ito.slab b := ⟨(half_lt_self w.hb).le,le_rfl⟩
  obtain ⟨M,hM⟩ := (compact_region w N V E).exists_bound_of_continuousOn
    (continuous_cost w G a hs)
  exact ⟨max M 0,le_max_right _ _,fun z hz => (le_abs_self _).trans
    ((hM z hz).trans (le_max_left _ _))⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
