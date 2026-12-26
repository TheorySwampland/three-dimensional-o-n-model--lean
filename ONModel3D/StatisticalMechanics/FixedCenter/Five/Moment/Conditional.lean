module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Budget

/-! Costs at a single vertex, with its radius sampled from the unweighted law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Set Split MeasureTheory

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J : E → ℝ} {C D l r : ℝ} {d : V → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} {Y : Ω → ℝ}

def gain (C l : ℝ) (m K : ℕ) := (multiplier C l m * (1+(K:ℝ)) ^ (2*(m+1))) ^ 2

variable (hY : Radius μ Y m C) (hc : 0 < C) (h : Network u v J D) (s : E → ℝ)
  (hd : Box d) (i : V) (K : ℕ)
include hY hc h hd

theorem Radius.above_budget (hl : 1 ≤ l) (hl' : l < 2) (hr : 0 < r) (hr' : r ≤ 1) :
    (∫ x, high l r (Y x) * imbalance u v J s (Function.update d i (Y x)) i ∂μ) ≤
      ∫ x, budget u v J s (Function.update d i (Y x)) i K (gain C l m K)
        (2*r^(-l)) (2*r^(-l)*decay D K) ∂μ := by
  have hs := imbalance_signal h s hd i K
  refine (hY.high_bound hc hs hl hl' hr hr').trans_eq ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [budget, gain, Function.update_self]
    ring
  · exact ((hY.cont.mul (hs.continuous.comp hY.cont)).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  · exact ((hs.error.comp hY.cont).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _

theorem Radius.below_budget (hr : 0 < r) :
    (∫ x, belowMass u v J s (Function.update d i (Y x)) i r ∂μ) ≤
      ∫ x, budget u v J s (Function.update d i (Y x)) i K 0 (4*C*r)
        (4*C*r*(1+(K:ℝ))) ∂μ := by
  let g (z) := visitWeight u v J s (Function.update d i z) i
  have hg : Continuous g := (continuous_visitWeight h s i).comp (continuous_line d i)
  have hm : MonotoneOn g (Icc 0 1) := by
    intro x hx y _ hxy
    refine visitWeight_mono h s i (Angular.update_mem (box_mem hd) i hx) fun j => ?_
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hxy
    · simp only [Function.update_of_ne hj, le_refl]
  have hn (z) (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ g z :=
    visitWeight_nonneg h s (Angular.update_mem (box_mem hd) i hz) i
  obtain ⟨hi, he⟩ := hY.low_mul hr hg hm hn
  refine le_trans (integral_mono_of_nonneg ?_ hi ?_) (he.trans ?_)
  · filter_upwards [hY.pos] with x hx
    exact belowMass_nonneg h s (box_update hd i ⟨hx,(hY.mem x).2⟩) i r
  · filter_upwards [hY.pos] with x hx
    simpa only [Function.update_self] using
      belowMass_le h s (box_update hd i ⟨hx,(hY.mem x).2⟩) i r
  rw [← integral_const_mul]
  have hb := (continuous_budget h s i K 0 (4*C*r) (4*C*r*(1+(K:ℝ)))).comp
    ((continuous_line d i).comp hY.cont)
  refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (by positivity) (hn _ (hY.mem x)))
    (hb.integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall fun x => ?_)
  refine (mul_le_mul_of_nonneg_left
    (visitWeight_le h s (Angular.update_mem (box_mem hd) i (hY.mem x)) i K)
    (by positivity : 0 ≤ 4*C*r)).trans_eq ?_
  unfold budget
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
