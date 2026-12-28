module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Average
public import UniqueCFT.Geometry.Cone.Angular.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A tilted diamond is bounded by its supporting wedge. Pairing
opposite wedges cancels the boost, and finite sorting preserves the
angular mean. The auxiliary diameter is increased before the cutoff
is removed, so even a jump of the vertical reading is harmless. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Filter MeasureTheory Set UniqueCFT.Geometry.Cone
open scoped Topology Real

variable {L F : ℝ → ℝ} {t E r ε : ℝ}

private theorem opposite (hi : Integrable F turn) (hp : Function.Periodic F (2 * π))
    {B : ℝ} (hw : ∀ θ, F θ + F (θ + π) ≤ B) : mean F ≤ B / 2 := by
  have hj : Integrable (fun θ => F (θ + π)) turn := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le turn_pos.le).mp
    apply (IntervalIntegrable.comp_add_right_iff (by finiteness)).mpr
    exact hp.intervalIntegrable₀ turn_pos.ne'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le turn_pos.le).mpr hi) _ _
  have hs : (∫ θ, F (θ + π) ∂turn) = ∫ θ, F θ ∂turn := by
    simpa only [sub_neg_eq_add] using integral_shift hp (-π)
  have hh := integral_mono (hi.add hj) (integrable_const B) hw
  simp only [Pi.add_apply] at hh
  rw [integral_add hi hj, hs, turn_integral_const] at hh
  exact (div_le_iff₀ turn_pos).mpr (by linarith only [hh])

/-- The inverse profiles for a single positive tilt cutoff. The
comparison uses a common valuation only at this cutoff and length. -/
theorem of_profile (hr : 0 < r) (he : ε ∈ Ioc (0 : ℝ) 1)
    (h : ProfilePair ε r F L) (hm : Measurable F)
    (hw : ∀ θ, F θ + F (θ + π) ≤ r * E) :
    AtMost (fun c => L (r / (ε + (1 - ε) * c))) (r * E / 2) := by
  have heq := h.equalMean hr he hm
  have hper : Function.Periodic F (2 * π) := by
    obtain ⟨_, H, _, hF, _⟩ := h
    intro θ
    rw [← (hF _).2, ← (hF θ).2]
    apply congrArg H
    funext y
    simp only [tilted, Real.cos_add_two_pi, Real.sin_add_two_pi]
  obtain ⟨hi, hav⟩ := mean_arcsine (F := fun c => L (r / (ε + (1 - ε) * c))) heq.right
  exact ⟨hi, hav.trans_le (heq.eq.symm.trans_le (opposite heq.left hper hw))⟩

/-- Data at a fixed past tip. The baseline t is the distance between
the past tip and the lower integration endpoint. -/
structure Disk (L : ℝ → ℝ) (t E : ℝ) : Prop where
  positive : 0 < t
  nonneg : ∀ u, t ≤ u → 0 ≤ L u
  tilt : ∀ r, t ≤ r → ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ F : ℝ → ℝ,
    ProfilePair ε r F L ∧ Measurable F ∧ ∀ θ, F θ + F (θ + π) ≤ r * E

theorem Disk.mono (h : Disk L t E) : MonotoneOn L (Ici t) := by
  intro x hx y _ hxy
  have hx' := h.positive.trans_le hx
  have hy := hx'.trans_le hxy
  have he : x / y ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hx' hy, (div_le_one hy).mpr hxy⟩
  obtain ⟨_, ⟨_, _, hv, _, hl⟩, _⟩ := h.tilt x hx _ he
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hx'.ne'] at hl
  obtain ⟨h₁, e₁⟩ := hl x ⟨le_rfl, hxy⟩
  obtain ⟨h₂, e₂⟩ := hl y ⟨hxy, le_rfl⟩
  rw [← e₁, ← e₂]
  exact hv.mono h₂ h₁ (fun u => div_le_div_of_nonneg_left (by positivity) hx' hxy)

theorem measurable_sample (ht : 0 < t) (hm : MonotoneOn L (Ici t)) :
    AEStronglyMeasurable (fun c => L (t / c)) (volume.restrict (Ioo 0 1)) := by
  have he : Monotone (fun x => L (max t x)) :=
    fun _ _ h => hm (le_max_left _ _) (le_max_left _ _) (max_le_max le_rfl h)
  refine (he.measurable.comp (show Measurable (fun c : ℝ => t / c) by fun_prop)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with c hc
  change L (max t (t / c)) = L (t / c)
  rw [max_eq_right ((le_div_iff₀ hc.1).mpr (mul_le_of_le_one_right ht.le hc.2.le))]

private theorem sample_ge (ht : 0 < t) {c e : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (he : e ∈ Ioc (0 : ℝ) 1) :
    t ≤ (t + e) / (e ^ 2 + (1 - e ^ 2) * c) := by
  have h₁ : 0 < e ^ 2 := pow_pos he.1 _
  have h₂ := sub_nonneg.mpr (pow_le_one₀ he.1.le he.2 (n := 2))
  have hp := add_pos_of_pos_of_nonneg h₁ (mul_nonneg h₂ hc.1.le)
  apply (le_div_iff₀ hp).mpr
  refine (mul_le_of_le_one_right ht.le ?_).trans (le_add_of_nonneg_right he.1.le)
  linarith only [mul_le_of_le_one_right h₂ hc.2.le]

/-- No regularity at a single vertical diameter is used here. With
cutoff e² and diameter t+e, each fixed angle eventually samples a
diamond containing its intended open diamond. -/
theorem Disk.bound (h : Disk L t E) :
    AtMost (fun c => L (t / c)) (t * E / 2) := by
  let d (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hd (n) : d n ∈ Ioc (0 : ℝ) 1 :=
    ⟨by unfold d; positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩
  have hz : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := h.positive
  refine AtMost.limit (F := fun n c => L ((t + d n) / (d n ^ 2 + (1 - d n ^ 2) * c)))
    (b := fun n => (t + d n) * E / 2) ?_ ?_
    (fun n c hc => h.nonneg _ (sample_ge ht hc (hd n)))
    (fun c hc => h.nonneg _ ((le_div_iff₀ hc.1).mpr (mul_le_of_le_one_right ht.le hc.2.le)))
    (measurable_sample ht h.mono) ?_
  · intro n
    have he : d n ^ 2 ∈ Ioc (0 : ℝ) 1 :=
      ⟨pow_pos (hd n).1 _, pow_le_one₀ (hd n).1.le (hd n).2⟩
    obtain ⟨F, hp, hm, hw⟩ := h.tilt _ (le_add_of_nonneg_right (hd n).1.le) _ he
    exact of_profile (add_pos ht (hd n).1) he hp hm hw
  · simpa only [add_zero] using ((hz.const_add t).mul_const E).div_const 2
  · intro c hc y hy
    have hlim : Tendsto (fun n => t * d n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hz.const_mul t
    filter_upwards [hlim.eventually_lt_const hc.1] with n hn
    apply hy.trans_le
    apply h.mono _ (sample_ge ht hc (hd n))
    · have h₁ : 0 < d n ^ 2 := pow_pos (hd n).1 _
      have h₂ := sub_nonneg.mpr (pow_le_one₀ (hd n).1.le (hd n).2 (n := 2))
      have hp := add_pos_of_pos_of_nonneg h₁ (mul_nonneg h₂ hc.1.le)
      rw [div_le_div_iff₀ hc.1 hp]
      nlinarith only [mul_lt_mul_of_pos_right hn (hd n).1, mul_pos (mul_pos ht h₁) hc.1]
    · exact (le_div_iff₀ hc.1).mpr (mul_le_of_le_one_right ht.le hc.2.le)

theorem Disk.ray {F : ℝ → ℝ} {a Y : ℝ}
    (h : Disk (fun u => F (u - a)) (a + Y) E) :
    let k := fun b => F b * Real.sqrt (a + Y) / (π * (a + b) * Real.sqrt (b - Y))
    IntegrableOn k (Ioi Y) ∧ (∫ b in Ioi Y, k b) ≤ (a + Y) * E / 2 :=
  h.bound.ray h.positive

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
