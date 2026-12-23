module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Side
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Tower

/-! Arms and crossed marks have finite mass in a small ball around the origin. The mass from the origin is an average of masses from all sites of a ball for one larger leg window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ s : ℝ}
  {b : Point 2 → ℝ} {x y z : Point 2} {H : Point 2 → Point 2 → ℝ}

/-- A window which is one on the ball of radius 2δ. -/
def disc (δ : ℝ) (X : Point 2) : ℝ := max 0 (min 1 (3-‖X‖/δ))

theorem disc_one (hδ : 0 < δ) (h : ‖x‖ ≤ 2*δ) : disc δ x = 1 := by
  have := (div_le_iff₀ hδ).mpr h
  rw [disc,min_eq_left (by linarith only [this]),max_eq_right zero_le_one]

theorem disc_spread (hδ : 0 < δ) : Spread (3*δ) (disc δ) := by
  refine ⟨continuous_const.max (continuous_const.min (continuous_const.sub (continuous_norm.div_const δ))),
    fun X => le_max_left ..,fun X hX => ?_⟩
  by_contra hn
  refine hX (max_eq_left ((min_le_right ..).trans ?_))
  have := (lt_div_iff₀ hδ).mpr (not_le.mp hn)
  linarith only [this]

/-- A mass from the origin which is bounded by the masses from all sites of a ball is finite. -/
theorem ball_average {f : Point 2 → ℝ} (hδ : 0 < δ) (hs : 3*δ ≤ s) {C : ℝ}
    (h : ∀ X z, ‖X‖ ≤ δ → ‖z‖ ≤ δ → f z ≤ C*H X (X+z))
    (hC : 0 ≤ C) (hd : ∀ π φ, Spread s π → Spread s φ → double π φ H ≠ ⊤) :
    ∫⁻ z in Metric.closedBall 0 δ, ENNReal.ofReal (f z) ≠ ⊤ := by
  have hD : Spread s (disc δ) := ⟨(disc_spread hδ).continuous,(disc_spread hδ).nonneg,fun X hX => ((disc_spread hδ).inside X hX).trans hs⟩
  let B := Metric.closedBall (0:Point 2) δ
  have key (X : Point 2) (hX : X ∈ B) : ∫⁻ z in B, ENNReal.ofReal (f z) ≤
      ENNReal.ofReal C*(ENNReal.ofReal (disc δ X)*mass (disc δ) (H X)) := by
    have hX' := mem_closedBall_zero_iff.mp hX
    have e := lintegral_add_left_eq_self (μ := (volume : Measure (Point 2)))
      (fun z => ENNReal.ofReal C*(ENNReal.ofReal (disc δ z)*ENNReal.ofReal (H X z))) X
    rw [disc_one hδ (by linarith only [hX',hδ]),ENNReal.ofReal_one,one_mul,mass,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← e]
    refine (setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun z hz => ?_).trans (setLIntegral_le_lintegral _ _)
    have hz' := mem_closedBall_zero_iff.mp hz
    rw [disc_one hδ (by linarith only [norm_add_le X z,hX',hz']),ENNReal.ofReal_one,one_mul,← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (h X z hX' hz')
  have h₁ : volume B*∫⁻ z in B, ENNReal.ofReal (f z) ≤ ENNReal.ofReal C*double (disc δ) (disc δ) H := by
    rw [mul_comm,← setLIntegral_const,double,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (setLIntegral_mono' Metric.isClosed_closedBall.measurableSet key).trans (setLIntegral_le_lintegral _ _)
  have h₂ : volume B ≠ 0 := (Metric.measure_closedBall_pos volume 0 hδ).ne'
  intro ht
  change ∫⁻ z in B, ENNReal.ofReal (f z) = ⊤ at ht
  rw [ht,ENNReal.mul_top h₂] at h₁
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hd _ _ hD hD) (top_le_iff.mp h₁)

/-- One leg window at a smaller distance dominates all small translates of a leg window. -/
theorem leg_dominate (hb : Leg t b) (ht : 0 < t) : ∃ (b' : Point 2 → ℝ) (C : ℝ), Leg (t/4) b' ∧ 0 ≤ C ∧
    ∀ X, ‖X‖ ≤ t/2 → ‖X‖ ≤ 1 → Leg (t/4) (move X b) ∧ move X b ≤ C • b' := by
  obtain ⟨M,L,hB⟩ := hb.bump
  have hL : (0:ℝ) < (L:ℝ)+1 := by positivity
  refine ⟨plateau (t/2) (L+1),M,⟨plateau_continuous,plateau_nonneg,?_,fun q hq => ?_⟩,hB.scale_nonneg,fun X hX hX' =>
    ⟨(hb.move X).weaken (by linarith only [hX,ht]),fun q => ?_⟩⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0:Point 2) (2*((L:ℝ)+1))) fun q hq => ?_
    by_contra hn
    exact hq (mem_closedBall_zero_iff.mpr (plateau_support (by positivity) hL hn).2)
  · have := (plateau_support (by positivity) hL hq).1
    linarith only [this]
  · rw [Pi.smul_apply,smul_eq_mul]
    by_cases hq : move X b q = 0
    · rw [hq]
      exact mul_nonneg hB.scale_nonneg (plateau_nonneg q)
    · have h₁ := hb.clear _ hq
      have h₂ := hB.support _ hq
      have h₃ := norm_sub_le q X
      have h₄ := norm_le_norm_add_norm_sub' q X
      rw [plateau_one (by positivity) hL (by linarith only [h₁,h₃,hX]) (by linarith only [h₂,h₄,hX']),mul_one]
      exact hB.upper _

variable (W : World ν η U v)
include W

theorem shift_w {b' : Point 2 → ℝ} {C : ℝ} (hC : 0 ≤ C) (hs : 0 < s) (hb' : Leg s b') (hx : Leg s (move x b)) (hc : move x b ≤ C • b')
    (h₁ : ‖(0:Point 2)‖ < t) (h₂ : ‖z‖ < t) (h₃ : ‖x‖ < s) (h₄ : ‖x+z‖ < s) :
    (limitField ν U v t).w b 0 z ≤ C*(limitField ν U v s).w b' x (x+z) := by
  by_cases h₀ : z = 0
  · rw [field_w_off fun h => h.2.2 h₀.symm]
    exact mul_nonneg hC (w_nonneg W hb' _ _)
  have h₅ : x ≠ x+z := fun e => h₀ (add_eq_left.mp e.symm)
  refine le_trans (le_of_eq ?_) ((lawful W hs).w_le hx hb' hC hc x (x+z))
  have := gaze_move W.joint (p := fun _ : Unit => b) (q := armLabels) x (two_injective (Ne.symm h₀))
  rw [two_points (·+x),zero_add,add_comm z x] at this
  rw [field_w h₁ h₂ (Ne.symm h₀),field_w h₃ h₄ h₅,← this]

theorem shift_n {b' : Point 2 → ℝ} {C : ℝ} (hC : 0 ≤ C) (hs : 0 < s) (hb' : Leg s b') (hx : Leg s (move x b)) (hc : move x b ≤ C • b')
    (h₁ : ‖(0:Point 2)‖ < t) (h₂ : ‖z‖ < t) (h₃ : ‖x‖ < s) (h₄ : ‖x+z‖ < s) :
    (limitField ν U v t).n b b 0 z ≤ C^2*(limitField ν U v s).n b' b' x (x+z) := by
  by_cases h₀ : z = 0
  · rw [field_n_off fun h => h.2.2 h₀.symm]
    exact mul_nonneg (sq_nonneg C) (n_nonneg W hb' hb' _ _)
  have h₅ : x ≠ x+z := fun e => h₀ (add_eq_left.mp e.symm)
  refine le_trans (le_of_eq ?_) ((lawful W hs).n_le hx hb' hC hc x (x+z))
  have := cross_move W x b b (Ne.symm h₀)
  rw [zero_add,add_comm z x] at this
  rw [field_n h₁ h₂ (Ne.symm h₀),field_n h₃ h₄ h₅,← this]

/-- The mass of arms and of crossed marks near the origin. -/
theorem lawful_finite (ht : 0 < t) (hb : Leg t b) : ∃ δ : ℝ, 0 < δ ∧ Finite (limitField ν U v t) b δ := by
  obtain ⟨b',C,hb',hC,h⟩ := leg_dominate hb ht
  let δ := min (t/32) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have h₁ : δ ≤ t/32 := min_le_left ..
  have h₂ : δ ≤ 1/2 := min_le_right ..
  have hs : t/8 < t/4 := by linarith only [ht]
  have hs' : 0 < t/4 := by linarith only [ht]
  have hd : 3*δ ≤ t/8 := by linarith only [h₁,ht]
  have h₀ : ‖(0:Point 2)‖ < t := by rwa [norm_zero]
  have hz (z : Point 2) (hz : ‖z‖ ≤ δ) : ‖z‖ < t := by linarith only [hz,h₁,ht]
  have hX (X : Point 2) (hX : ‖X‖ ≤ δ) : ‖X‖ < t/4 := by linarith only [hX,h₁,ht]
  have hXz (X z : Point 2) (hX : ‖X‖ ≤ δ) (hz : ‖z‖ ≤ δ) : ‖X+z‖ < t/4 := by linarith only [norm_add_le X z,hX,hz,h₁,ht]
  have g (X : Point 2) (hX : ‖X‖ ≤ δ) := h X (by linarith only [hX,h₁,ht]) (by linarith only [hX,h₂])
  refine ⟨δ,hδ,⟨?_,?_⟩⟩
  · exact ball_average hδ hd (fun X z k₁ k₂ => shift_w W hC hs' hb' (g X k₁).1 (g X k₁).2 h₀ (hz z k₂) (hX X k₁) (hXz X z k₁ k₂))
      hC fun π φ hπ hφ => side_finite W hπ hφ hb' hs
  · exact ball_average hδ hd (fun X z k₁ k₂ => shift_n W hC hs' hb' (g X k₁).1 (g X k₁).2 h₀ (hz z k₂) (hX X k₁) (hXz X z k₁ k₂))
      (sq_nonneg C) fun π φ hπ hφ => cross_finite W hπ hφ hb' hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
