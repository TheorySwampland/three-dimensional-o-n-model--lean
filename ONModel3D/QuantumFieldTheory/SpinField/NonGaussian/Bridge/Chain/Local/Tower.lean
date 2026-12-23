module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Common

/-! An increasing family of leg windows around a compact set. A translate of one member lies below a slightly later member, and every window supported in the compact set is controlled by the family. An annular plateau serves as a mark around the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric
open scoped ENNReal Topology

variable {K : Set (Point 2)} {t s s' r η : ℝ} {b : Point 2 → ℝ} {q h y : Point 2}

/-- The tent of height s above the set K with slope 1/t. -/
def tower (K : Set (Point 2)) (t s : ℝ) (q : Point 2) : ℝ := max 0 (s-infDist q K/t)

theorem tower_nonneg : 0 ≤ tower K t s := fun _ => le_max_left ..

theorem tower_mono (h : s ≤ s') : tower K t s ≤ tower K t s' :=
  fun _ => max_le_max le_rfl (sub_le_sub_right h _)

theorem tower_continuous : Continuous (tower K t s) :=
  continuous_const.max (continuous_const.sub ((continuous_infDist_pt K).div_const t))

theorem tower_near (ht : 0 < t) (hs : s ≤ 1) (h : tower K t s q ≠ 0) : infDist q K < t := by
  by_contra! hn
  refine h (max_eq_left ?_)
  have := (le_div_iff₀ ht).mpr (by rwa [one_mul] : 1*t ≤ infDist q K)
  linarith only [this,hs]

theorem tower_leg (hK : IsCompact K) (hn : K.Nonempty) (hc : ∀ q ∈ K, 4*t ≤ ‖q‖) (ht : 0 < t)
    (hs : s ≤ 1) : Leg (3*t) (tower K t s) where
  continuous := tower_continuous
  nonneg := tower_nonneg
  compact := by
    refine HasCompactSupport.intro (hK.isBounded.cthickening (δ := t)).isCompact_closure fun q hq => ?_
    by_contra h
    exact hq (subset_closure (mem_cthickening_of_edist_le q _ t K
      (Classical.choose_spec ((infDist_lt_iff hn).mp (tower_near ht hs h))).1 (by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal
          (Classical.choose_spec ((infDist_lt_iff hn).mp (tower_near ht hs h))).2.le)))
  clear q hq := by
    obtain ⟨k,hk,hd⟩ := (infDist_lt_iff hn).mp (tower_near ht hs hq)
    have h₁ := hc k hk
    rw [dist_eq_norm] at hd
    linarith only [h₁,hd,norm_le_norm_add_norm_sub' k q,norm_sub_rev k q]

theorem tower_move (ht : 0 < t) (h : Point 2) :
    move h (tower K t s) ≤ tower K t (s+‖h‖/t) := by
  intro q
  refine max_le_max le_rfl ?_
  have h₁ : infDist q K ≤ infDist (q-h) K+‖h‖ := (infDist_le_infDist_add_dist (s := K) (x := q)
    (y := q-h)).trans_eq (by rw [dist_eq_norm,sub_sub_cancel])
  have h₂ := div_le_div_of_nonneg_right h₁ ht.le
  rw [add_div] at h₂
  linarith only [h₂]

theorem tower_quarter (ht : 0 < t) (h : infDist q K ≤ t/4) : 1/4 ≤ tower K t (1/2) q := by
  refine le_max_of_le_right ?_
  have := (div_le_iff₀ ht).mpr (h.trans_eq (by ring) : infDist q K ≤ 1/4*t)
  linarith only [this]

theorem tower_nonzero (hn : K.Nonempty) (ht : 0 < t) : tower K t (1/2) ≠ 0 := by
  obtain ⟨q,hq⟩ := hn
  intro h
  have := tower_quarter (K := K) (q := q) ht (by rw [infDist_zero_of_mem hq]; positivity)
  rw [h] at this
  norm_num at this

/-- Every window supported in K is controlled by the middle member of the family. -/
theorem tower_held (hK : IsCompact K) (hc : ∀ q ∈ K, 4*t ≤ ‖q‖) (ht : 0 < t)
    (hb : Continuous b) (h₀ : 0 ≤ b) (hs : ∀ q, b q ≠ 0 → q ∈ K) :
    Held t (tower K t (1/2)) (t/4) b := by
  have hk : HasCompactSupport b := HasCompactSupport.intro hK fun q hq => by
    by_contra h
    exact hq (hs q h)
  have hl : Leg (4*t) b := ⟨hb,h₀,hk,fun q hq => hc q (hs q hq)⟩
  obtain ⟨M,hM⟩ := hb.bounded_above_of_compact_support hk
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hd {q h : Point 2} (hh : ‖h‖ ≤ t/4) (hq : b (q-h) ≠ 0) : 1/4 ≤ tower K t (1/2) q := by
    refine tower_quarter ht ((infDist_le_dist_of_mem (hs _ hq)).trans ?_)
    rwa [dist_eq_norm,sub_sub_cancel]
  have hm (h : Point 2) (hh : ‖h‖ ≤ t/4) : Leg t (move h b) ∧ move h b ≤ (4*M) • tower K t (1/2) := by
    refine ⟨(hl.move h).weaken (by linarith only [hh,ht]),fun q => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases hq : b (q-h) = 0
    · rw [move,hq]
      exact mul_nonneg (by positivity) (tower_nonneg q)
    · have h₁ := mul_le_mul_of_nonneg_left (hd hh hq) (show 0 ≤ 4*M by positivity)
      have h₂ := (le_abs_self _).trans (hM (q-h))
      change b (q-h) ≤ _
      linarith only [h₁,h₂]
  have h0 : move 0 b = b := funext fun q => by rw [move,sub_zero]
  have hz := hm 0 (by rw [norm_zero]; positivity)
  rw [h0] at hz
  refine ⟨⟨hz.1,fun ε hε => ?_,4*M,by positivity,hz.2⟩,4*M,by positivity,hz.2,hm⟩
  obtain ⟨d,hd',hu⟩ := Metric.uniformContinuous_iff.mp (hk.uniformContinuous_of_continuous hb) (ε/4)
    (by positivity)
  refine ⟨min (d/2) (t/4),by positivity,fun h hh => ⟨(hm h (hh.trans (min_le_right ..))).1,fun q => ?_⟩⟩
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hq : b (q-h) = 0
  · rw [move,hq]
    exact add_nonneg (h₀ q) (mul_nonneg hε.le (tower_nonneg q))
  · have h₁ := mul_le_mul_of_nonneg_left (hd (hh.trans (min_le_right ..)) hq) hε.le
    have h₂ := hu (a := q-h) (b := q) (by
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg]
      linarith only [hh.trans (min_le_left ..),hd'])
    rw [Real.dist_eq] at h₂
    change b (q-h) ≤ _
    linarith only [h₁,(abs_lt.mp h₂).2]

/-- An even mark which is one between the radii η and r. -/
def plateau (η r : ℝ) (y : Point 2) : ℝ := max 0 (min 1 (min (2*‖y‖/η-1) (2-‖y‖/r)))

theorem plateau_nonneg : 0 ≤ plateau η r := fun _ => le_max_left ..

theorem plateau_le (y : Point 2) : plateau η r y ≤ 1 := max_le zero_le_one (min_le_left ..)

theorem plateau_even (y : Point 2) : plateau η r (-y) = plateau η r y := by rw [plateau,plateau,norm_neg]

theorem plateau_continuous : Continuous (plateau η r) :=
  continuous_const.max (continuous_const.min (((((continuous_const.mul continuous_norm).div_const η)).sub
    continuous_const).min (continuous_const.sub (continuous_norm.div_const r))))

theorem plateau_one (hη : 0 < η) (hr : 0 < r) (h₁ : η ≤ ‖y‖) (h₂ : ‖y‖ ≤ r) : plateau η r y = 1 := by
  have h₃ := (one_le_div hη).mpr h₁
  have h₄ := (div_le_one hr).mpr h₂
  have h₅ : 2*‖y‖/η = 2*(‖y‖/η) := by ring
  rw [plateau,min_eq_left (le_min (by linarith only [h₃,h₅]) (by linarith only [h₄])),max_eq_right zero_le_one]

theorem plateau_support (hη : 0 < η) (hr : 0 < r) (h : plateau η r y ≠ 0) : η/2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2*r := by
  have hp : 0 < min 1 (min (2*‖y‖/η-1) (2-‖y‖/r)) := by
    by_contra! hn
    exact h (max_eq_left hn)
  have h₁ := hp.trans_le ((min_le_right ..).trans (min_le_left ..))
  have h₂ := hp.trans_le ((min_le_right ..).trans (min_le_right ..))
  have h₃ : 1 < 2*‖y‖/η := by linarith only [h₁]
  have h₄ : ‖y‖/r < 2 := by linarith only [h₂]
  rw [lt_div_iff₀ hη] at h₃
  rw [div_lt_iff₀ hr] at h₄
  exact ⟨by linarith only [h₃],h₄.le⟩

theorem plateau_mark (hη : 0 < η) (hr : 0 < r) (h : 2*r < t) : Mark t 0 (plateau η r) :=
  ⟨plateau_continuous,plateau_nonneg,⟨2*r,h,fun _ hy => (plateau_support hη hr hy).2⟩,
    ⟨η/2,by positivity,fun y hy => by rw [sub_zero]; exact (plateau_support hη hr hy).1⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
