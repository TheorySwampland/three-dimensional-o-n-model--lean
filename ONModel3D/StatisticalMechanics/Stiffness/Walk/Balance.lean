module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Stay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One step of the path has total mass at most one, and the mean time spent at
the current site is paid by the decrease of the total time left in a finite
set of sites, continuity/road.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Set ProbabilityTheory
open Color
open Mark (Axes)
open Directional (adjacent)
open scoped ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N}

/-- Both coordinates and the mean sign of the first colour are positive at x. -/
def Lively (β : ℝ) (E : Axes N) (x : Site) (η : SpinConfiguration N) : Prop :=
  0 < amplitude E.p η x ∧ 0 < amplitude E.q η x ∧ 0 < magnet β 0 (amplitude E.p η) x

theorem density_eq_zero (hβ : 0 ≤ β) (h : ¬ Lively β E x η) (θ : ℝ) : density β E x θ η = 0 := by
  classical
  rw [density, indicator_apply]
  split_ifs with ha
  · have hm : magnet β 0 (amplitude E.p η) x = 0 := by
      refine le_antisymm (not_lt.mp fun hm => h ⟨ha.1, ha.2.1, hm⟩)
        (magnet_nonneg hβ le_rfl (amplitude_nonneg' _ _) x)
    rw [hm, div_zero, ENNReal.ofReal_zero]
  · rfl

/-- The balance of a decreasing weight along one stay. -/
theorem lintegral_stay (hβ : 0 ≤ β) (h : η ∈ covered E) (hl : Lively β E x η) {w w' : ℝ → ℝ}
    (hw : ∀ θ, HasDerivAt w (w' θ) θ) (hwn : ∀ θ ∈ Icc 0 (rest E x η), 0 ≤ w θ)
    (hwd : ∀ θ ∈ Icc 0 (rest E x η), w' θ ≤ 0) :
    ∫⁻ θ in Ioo 0 (Real.pi / 2), density β E x θ η * (ENNReal.ofReal (-w' θ) *
        ENNReal.ofReal (magnet β 0 (amplitude E.p (swirlAt E x θ η)) x) + ENNReal.ofReal (w θ) *
          ∑ y ∈ adjacent x, toss β E x y (swirlAt E x θ η)) = ENNReal.ofReal (w 0) := by
  obtain ⟨hp, hq, hm⟩ := hl
  have hn := amplitude_nonneg' E.p η
  have hs := lintegral_sweep (f := fun t => climb β (amplitude E.p η) x t /
      magnet β 0 (amplitude E.p η) x) (f' := fun t => tilt β (amplitude E.p η) x t *
        pressure β (Function.update (amplitude E.p η) x t) x / magnet β 0 (amplitude E.p η) x)
    hq hp (fun t ht => (hasDerivAt_climb hβ hn x ht).div_const _)
    (by simp only [climb_zero hβ hn x, zero_div])
    (fun t ht => div_nonneg (by
      rw [climb_eq hβ hn x ht]
      exact mul_nonneg (tilt_pos _ _ _ _).le
        (magnet_nonneg hβ le_rfl (update_nonneg hn ht) x)) hm.le)
    (fun t ht => div_nonneg (mul_nonneg (tilt_pos _ _ _ _).le
      (pressure_nonneg hβ (update_nonneg hn ht) x)) hm.le) hw hwn hwd
  rw [climb_self, div_self hm.ne', mul_one] at hs
  rw [← hs]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  by_cases hd : 0 < amplitude E.p η x * Real.cos θ - amplitude E.q η x * Real.sin θ
  · have ha : η ∈ ahead E x θ := ⟨hp, hq, hd⟩
    have hθ' : θ ∈ Icc 0 (rest E x η) := ⟨hθ.1.le, ((sub_pos_iff hq hθ).mp hd).le⟩
    have hu := update_nonneg (x := x) hn hd.le
    rw [ite_eq_left hd, mul_add, mul_left_comm, mul_left_comm _ (ENNReal.ofReal (w θ)),
      density_mul_magnet hβ h ha, density_mul_toss hβ h hθ ha,
      ← ENNReal.ofReal_mul (neg_nonneg.mpr (hwd θ hθ')), ← ENNReal.ofReal_mul (hwn θ hθ'),
      ← ENNReal.ofReal_add]
    · refine mul_nonneg (neg_nonneg.mpr (hwd θ hθ')) (div_nonneg ?_ hm.le)
      rw [climb_eq hβ hn x hd.le]
      exact mul_nonneg (tilt_pos _ _ _ _).le (magnet_nonneg hβ le_rfl hu x)
    · exact mul_nonneg (hwn θ hθ') (mul_nonneg (add_nonneg
        (mul_nonneg hq.le (cos_pos_of_quarter hθ).le) (mul_nonneg hp.le
          (sin_nonneg_of_quarter hθ))) (div_nonneg (mul_nonneg (tilt_pos _ _ _ _).le
            (pressure_nonneg hβ hu x)) hm.le))
  · rw [ite_eq_right hd, density, indicator_of_notMem fun ha : η ∈ ahead E x θ => hd ha.2.2,
      zero_mul]

theorem lively_cover : Lively β E x (cover E η) ↔ Lively β E x η := by
  simp only [Lively, amplitude_p_cover, amplitude_q_cover]

theorem density_cover (β : ℝ) (E : Axes N) (x : Site) (θ : ℝ) (η : SpinConfiguration N) :
    density β E x θ (cover E η) = density β E x θ η := by
  classical
  simp only [density, indicator_apply, ahead, mem_ofPred_eq, amplitude_p_cover, amplitude_q_cover]

theorem measurable_tosses (hβ : 0 ≤ β) (E : Axes N) :
    Measurable fun w : State N => ∑ y ∈ adjacent w.1, toss β E w.1 y w.2 :=
  measurable_state fun x => Finset.measurable_fun_sum (adjacent x) fun y _ =>
    measurable_toss hβ E x y

/-- The path leaves every site before the end of the quadrant. -/
theorem lintegral_leave (hβ : 0 ≤ β) (hl : Lively β E x η) :
    ∫⁻ w, ∑ y ∈ adjacent w.1, toss β E w.1 y w.2 ∂hold β E (x, η) = 1 := by
  rw [lintegral_hold hβ E _ (measurable_tosses hβ E)]
  have h := lintegral_stay hβ (cover_mem E η) (lively_cover.mpr hl) (w := fun _ => 1)
    (w' := fun _ => 0) (fun θ => hasDerivAt_const _ _) (fun θ _ => zero_le_one) (fun θ _ => le_rfl)
  simpa only [neg_zero, ENNReal.ofReal_zero, zero_mul, zero_add, ENNReal.ofReal_one, one_mul,
    density_cover] using h

theorem lintegral_leave_le (hβ : 0 ≤ β) (E : Axes N) (z : State N) :
    ∫⁻ w, ∑ y ∈ adjacent w.1, toss β E w.1 y w.2 ∂hold β E z ≤ 1 := by
  by_cases hl : Lively β E z.1 z.2
  · exact (lintegral_leave hβ hl).le
  · rw [lintegral_hold hβ E _ (measurable_tosses hβ E)]
    simp only [density_eq_zero hβ hl, zero_mul, lintegral_zero, zero_le]

/-- The total time left in a finite set of sites. -/
def allowance (E : Axes N) (B : Finset Site) (η : SpinConfiguration N) : ℝ := ∑ y ∈ B, rest E y η

theorem allowance_nonneg (E : Axes N) (B : Finset Site) (η : SpinConfiguration N) :
    0 ≤ allowance E B η := Finset.sum_nonneg fun y _ => (rest_mem E y η).1

theorem allowance_le (E : Axes N) (B : Finset Site) (η : SpinConfiguration N) :
    allowance E B η ≤ B.card * (Real.pi / 2) := by
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun y _ => (rest_mem E y η).2

theorem measurable_allowance (E : Axes N) (B : Finset Site) : Measurable (allowance E B) :=
  Finset.measurable_fun_sum _ fun y _ => measurable_rest E y

theorem allowance_cover (E : Axes N) (B : Finset Site) (η : SpinConfiguration N) :
    allowance E B (cover E η) = allowance E B η := by
  simp only [allowance, rest, amplitude_p_cover, amplitude_q_cover]

theorem allowance_forward {B : Finset Site} (hx : x ∈ B) (h : η ∈ covered E) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (ha : η ∈ ahead E x θ) :
    allowance E B (swirlAt E x θ η) = allowance E B η - θ := by
  have h1 : ∑ y ∈ B.erase x, rest E y (swirlAt E x θ η) = ∑ y ∈ B.erase x, rest E y η :=
    Finset.sum_congr rfl fun y hy => rest_forward_ne (Finset.ne_of_mem_erase hy) E θ η
  rw [allowance, allowance, ← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hx, h1,
    rest_forward h hθ ha]
  ring

/-- The mean time spent at the current site is paid by the time left in a set. -/
theorem lintegral_time_le (hβ : 0 ≤ β) (E : Axes N) {B : Finset Site} (hx : x ∈ B)
    (η : SpinConfiguration N) :
    ∫⁻ w, (ENNReal.ofReal (magnet β 0 (amplitude E.p w.2) w.1) +
      ENNReal.ofReal (allowance E B w.2) * ∑ y ∈ adjacent w.1, toss β E w.1 y w.2)
        ∂hold β E (x, η) ≤ ENNReal.ofReal (allowance E B η) := by
  have hm : Measurable fun w : State N => ENNReal.ofReal (magnet β 0 (amplitude E.p w.2) w.1) +
      ENNReal.ofReal (allowance E B w.2) * ∑ y ∈ adjacent w.1, toss β E w.1 y w.2 :=
    (measurable_state fun x => (measurable_magnet' hβ (Local.axisP E) x).ennreal_ofReal).add
      (((measurable_allowance E B).comp measurable_snd).ennreal_ofReal.mul
        (measurable_tosses hβ E))
  rw [lintegral_hold hβ E _ hm]
  by_cases hl : Lively β E x η
  · have hc := cover_mem E η
    have hr : rest E x (cover E η) ≤ allowance E B (cover E η) :=
      Finset.single_le_sum (f := fun y => rest E y (cover E η))
        (fun y _ => (rest_mem E y _).1) hx
    have h := lintegral_stay hβ hc (lively_cover.mpr hl)
      (w := fun θ => allowance E B (cover E η) - θ) (w' := fun _ => -1)
      (fun θ => by simpa using (hasDerivAt_id θ).const_sub (allowance E B (cover E η)))
      (fun θ hθ => sub_nonneg.mpr (hθ.2.trans hr)) (fun θ _ => by norm_num)
    simp only [sub_zero, neg_neg, ENNReal.ofReal_one, one_mul, density_cover] at h
    rw [allowance_cover] at h
    rw [← h]
    refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_)
    by_cases ha : η ∈ ahead E x θ
    · have ha' : cover E η ∈ ahead E x θ := by
        simpa only [ahead, mem_ofPred_eq, amplitude_p_cover, amplitude_q_cover] using ha
      dsimp only
      rw [allowance_forward hx hc hθ ha', allowance_cover]
    · simp only [density, indicator_of_notMem ha, zero_mul]
  · simp only [density_eq_zero hβ hl, zero_mul, lintegral_zero, zero_le]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
