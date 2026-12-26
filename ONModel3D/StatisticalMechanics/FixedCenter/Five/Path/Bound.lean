module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Path.Middle
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Path.Entropy

/-! The two changes of twist and the rotation bound the optimal shifted cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

open Split Transport
variable {U W : (V → ℝ) → ℝ} {t a k L D : ℝ}

variable [DecidableEq V] {π : Measure ((V → ℝ) × (V → ℝ))}

theorem endpoint (h : Box d) (hn : Network u v J D)
    (ht : t ≤ 1) (hs : ∀ e, |s e| ≤ t) (ha : 0 < a) (hf : Continuous f) :
    avg d (plus u v J s d) f ≤
      2 * (avg d (force u v J d a) (cap d f) + D*t^2*Fintype.card V / a) := by
  have hp := plus_weight u v hn.strength s d
  have hc := cap_cont d hf
  have hw := hp.mono (W := fun w => 2 * cap d f w) h hf.continuousOn
    (continuous_const.mul hc).continuousOn (fun _ hw => le_cap hf hw)
  rw [avg_mul] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left
    ((cap_forward h hf).compare h hn ht hs ha hc) (by norm_num))

theorem shift_bound (h : Box d) (hn : Network u v J D)
    (ht : t ≤ 1) (hs : ∀ e, |s e| ≤ t) (ha : 0 < a) (hk : 0 < k)
    (hπ : IsOptimal (law d (plus u v J s d)) (law d (minus u v J s d)) (cost (shift k)) π) :
    (∫ z, cost (shift k) z ∂π) ≤
      4 * (D*t^2*Fintype.card V / a) + 4096 * avg d (force u v J d a) (radial d) / k^2 := by
  have hp := plus_weight u v hn.strength s d
  have hq := minus_weight u v hn.strength s d
  have := hp.prob h
  obtain ⟨f,g,hh⟩ := exists_dual isCompact_Icc (hp.ae_mem h) (hq.ae_mem h) (cost_lip d k) hπ
  have hf := hh.left.choose_spec.continuous
  have hg := hh.right.choose_spec.continuous
  rw [hh.integral_eq hπ.toIsPlan (hp.integrable h hf.continuousOn)
    (hq.integrable h hg.continuousOn)]
  change avg d _ f + avg d (fun w => plus u v J s d (d-w)) g ≤ _
  rw [hp.avg_flip h hg]
  apply (add_le_add (endpoint h hn ht hs ha hf)
    (endpoint h hn ht hs ha (f := fun w => g (d-w))
      (hg.comp (continuous_const.sub continuous_id)))).trans
  linarith only [field_cap (u := u) (v := v) h hn.strength ha.le hk hf hg hh.le]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path
end
