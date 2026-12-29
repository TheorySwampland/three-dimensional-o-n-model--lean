module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Unit

/-! # Looking at a shifted physical scale

The test wall belongs to the second time. Only the first observable
is reflected. The comparison constant is chosen before fixing a
window or a rate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (exponential error)
open Set MeasureTheory Real Curvature
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ β ν r K A ε : ℝ} {T : Template (signal V)}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}


private theorem terminal_gap {t u : ℝ} (ht : 0 < terminal t)
    (hu : t + log 16 ≤ u) : 8 * terminal t < terminal u := by
  have hn : 1 ≤ (terminal t:ℝ) := by exact_mod_cast ht
  have hs := exp_le_exp.mpr hu
  rw [exp_add,exp_log (by norm_num)] at hs
  have hfloor : (terminal t:ℝ) ≤ exp t := Nat.floor_le (exp_pos t).le
  have hh : 8 * (terminal t:ℝ) < (terminal u:ℝ) := by
    linarith only [hn,hs,hfloor,
      show exp u < (terminal u:ℝ)+1 from Nat.lt_floor_add_one _]
  exact_mod_cast hh

private theorem initial_le {s t R : ℝ} (ht : |t-s| ≤ R) :
    initial (exp (-R)) s ≤ terminal t := by
  apply Nat.floor_mono
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos s).le) (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [(abs_le.mp ht).1])

/-- Rate-independent comparison. The factor of sixteen is solely the
fixed separation required in the bounded prediction inequality. -/
theorem Table.shift (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (hc : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ R β : ℝ, 0 < β → β < ξ →
    ∀ᶠ s in atTop, ∀ t : ℝ, |t-s| ≤ R → ∀ u : ℝ, t + log 16 ≤ u →
      Shell.mirror μ (T.X s) (terminal u) ≤ C * exp (-(4 * (t-s))) *
        (signal V t + error β s) := by
  obtain ⟨C,hC,hw⟩ := WallGate.heatedPinning hc
  refine ⟨C,hC,?_⟩
  intro R β hβ hβξ
  filter_upwards [physical_window h.alpha h.kappa hβ hβξ h.unit h.room h.compare h.bounded R,
    T.bounded,T.localize _ (exp_pos (-R)),(tendsto_initial (exp_pos (-R))).eventually_gt_atTop 0]
    with s hs hb hl hi t ht u hu
  have hh := initial_le ht
  have hn := hi.trans_le hh
  have hx := hl.mono (Finset.coe_subset.mpr (Cut.box_subset hh))
  refine (Shell.mirror_le_prediction_bounded hμ hn hC
    (hw betaChi Threshold.betaChi_pos.le le_rfl _ hn).1 hb hx (terminal_gap hn hu)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  obtain ⟨j,hj⟩ := h.component s
  rw [hj, show -(4 * (t-s)) = ↑(4:ℕ) * (s-t) by push_cast; ring, Real.exp_natCast_mul]
  exact hs _ ht j

theorem error_fraction {s a : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) (hβ : 0 < β)
    (he : ∀ i, error β (s i) ≤ a i) {γ : ℝ} (hγ : β < γ) :
    Tendsto (fun i => error γ (s i) / a i) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun i => error β (s i)) atTop (𝓝 0) from
      tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop hβ).comp hs)) ?_ ?_
  · exact Eventually.of_forall fun i =>
      div_nonneg (Speed.error_pos ..).le ((Speed.error_pos _ _).trans_le (he i)).le
  filter_upwards [hs.eventually (Speed.error_rpow_le hγ (half_pos one_pos))] with i hi
  rw [div_le_iff₀ ((Speed.error_pos _ _).trans_le (he i))]
  have hi' := pow_le_pow_left₀ (Real.rpow_nonneg (Speed.error_pos ..).le _) hi 2
  rw [← Real.rpow_mul_natCast (Speed.error_pos ..).le] at hi'
  norm_num at hi'
  rw [sq] at hi'
  exact hi'.trans (mul_le_mul_of_nonneg_left (he i) (Speed.error_pos ..).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
