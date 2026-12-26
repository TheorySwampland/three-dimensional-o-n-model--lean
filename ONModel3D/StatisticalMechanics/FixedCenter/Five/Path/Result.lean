module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Path.Gap

/-! Conditional interpolation between first, shifted second and fourth costs, as in centerstep/axis.md. -/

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

/-- The linear term uses the exact first cost of an ordered optimizer of the shifted cost. -/
theorem square_shift (k : ℝ) {z : ℝ} (hz : 0 ≤ z) : z^2 ≤ shift k z + 2*k*z := by
  unfold shift
  rcases le_total z k with he | he
  · rw [max_eq_right (sub_nonpos.mpr he)]
    nlinarith [mul_le_mul_of_nonneg_right he hz]
  rw [max_eq_left (sub_nonneg.mpr he)]
  nlinarith only [sq_nonneg k]

def second (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (D t a k : ℝ) :=
  4 * (D*t^2*Fintype.card V / a) + 4096 * avg d (force u v J d a) (radial d) / k^2 +
    2*k * avg d (plus u v J s d) (gap d)

variable [DecidableEq V] {π : Measure ((V → ℝ) × (V → ℝ))}

theorem cost_le (h : Box d) (hn : Network u v J D)
    (ht : t ≤ 1) (hs : ∀ e, |s e| ≤ t) (ha : 0 < a) (hk : 0 < k)
    {c : ℝ → ℝ} (hc : Continuous c) (hb : ∀ z : ℝ, 0 ≤ z → c z ≤ z^2)
    (hπ : IsOptimal (law d (plus u v J s d)) (law d (minus u v J s d)) (cost c) π) :
    (∫ z, cost c z ∂π) ≤ second u v J s d D t a k := by
  obtain ⟨ρ,ho,ho'⟩ := ordered h u v hn.strength s (shift_convex k)
  have hp := plus_weight u v hn.strength s d
  have hq := minus_weight u v hn.strength s d
  have := hp.prob h
  have hi (f : ℝ → ℝ) (hf : Continuous f) : Integrable (cost f) ρ :=
    ho.toIsPlan.integrable isCompact_Icc (hp.ae_mem h) (hq.ae_mem h) (continuous_cost hf).continuousOn
  have hs' := hi (shift k) (by unfold shift; fun_prop)
  have ht' := (hi id continuous_id).const_mul (2*k)
  refine (hπ.minimal ρ ho.toIsPlan).trans ((integral_mono_ae (hi c hc) (hs'.add ht') ?_).trans ?_)
  · filter_upwards [ho'] with z hz
    change cost c z ≤ cost (shift k) z + 2*k * cost id z
    rw [cost,cost,cost,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => (hb _ (sub_nonneg.mpr (hz i))).trans
      (square_shift k (sub_nonneg.mpr (hz i)))
  simp only [Pi.add_apply]
  rw [integral_add hs' ht',integral_const_mul,first h hn.strength ho.toIsPlan]
  exact add_le_add (shift_bound h hn ht hs ha hk ho) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path
end
