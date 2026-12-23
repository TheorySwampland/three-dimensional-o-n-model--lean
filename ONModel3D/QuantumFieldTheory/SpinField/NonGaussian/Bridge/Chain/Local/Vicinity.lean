module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Compare

/-! The behaviour of arms near the origin. Arms of different leg windows are comparable, and they diverge with the magnetic profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Pair (profile)
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t : ℝ}
  {a b : Point 2 → ℝ} {x y : Point 2} (W : World ν η U v)
include W

omit W in
theorem near_zero (ht : 0 < t) {P : Point 2 → Prop} (h : ∀ᶠ y in 𝓝 (0:Point 2), P y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, ‖y‖ ≤ δ → ‖y‖ < t ∧ P y := by
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min (δ/2) (t/2),lt_min (half_pos hδ) (half_pos ht),fun y hy => ⟨?_,hh ?_⟩⟩
  · linarith only [hy,min_le_right (δ/2) (t/2),ht]
  · rw [dist_zero_right]
    linarith only [hy,min_le_left (δ/2) (t/2),hδ]

/-- Two arms from the origin in terms of the readings at the mark. -/
theorem arm_ratio (ha : Leg t a) (hb : Leg t b) (h₀ : ‖(0:Point 2)‖ < t) (hy : ‖y‖ < t) (hy₀ : (0:Point 2) ≠ y)
    (hA : 0 < gaze ν U v (fun _ : Unit => b) armLabel fun _ => y) (hL : 0 < legsValue ν U v b b y) :
    (limitField ν U v t).w a 0 y ≤ ((gaze ν U v (fun _ : Unit => a) armLabel fun _ => y)/(gaze ν U v (fun _ : Unit => b) armLabel fun _ => y) +
      2*legsValue ν U v a b y/legsValue ν U v b b y)*(limitField ν U v t).w b 0 y := by
  have h₁ := arm_exchange W ha hb h₀ hy hy₀
  have h₂ := arm_lower W hb h₀ hy hy₀
  rw [← arm_integral,← arm_integral,← (leg_profile W ha hy).2,← (leg_profile W hb hy).2] at h₁
  rw [← arm_integral,← (leg_profile W hb hy).2] at h₂
  rw [field_w h₀ hy hy₀,field_w h₀ hy hy₀]
  have hab : 0 ≤ legsValue ν U v a b y := (good_legs W ha hb).nonneg W.joint (fun k => by
    fin_cases k; exacts [ha.nonneg,hb.nonneg]) (spots_one hy)
  generalize (gaze ν U v (fun _ : Unit => a) armLabels ![0,y]) = wa at h₁ ⊢
  generalize (gaze ν U v (fun _ : Unit => b) armLabels ![0,y]) = wb at h₁ h₂ ⊢
  generalize (gaze ν U v (fun _ : Unit => b) armLabel fun _ => y) = B at h₁ h₂ hA ⊢
  generalize (gaze ν U v (fun _ : Unit => a) armLabel fun _ => y) = A at h₁ ⊢
  generalize legsValue ν U v b b y = J at h₂ hL ⊢
  generalize legsValue ν U v a b y = J' at h₁ hab ⊢
  generalize profile ν (U:Filter ι) v .magnetic (0-y) = G at h₁ h₂
  have h₃ : J'*G ≤ J'*(2*(wb*B)/J) := mul_le_mul_of_nonneg_left ((le_div_iff₀ hL).mpr (by linarith only [h₂])) hab
  have h₄ : wa ≤ (wb*A+J'*(2*(wb*B)/J))/B := (le_div_iff₀ hA).mpr (by linarith only [h₁,h₃])
  have e : (wb*A+J'*(2*(wb*B)/J))/B = (A/B+2*J'/J)*wb := by field_simp
  rw [e] at h₄
  linarith only [h₄]

/-- Comparison, divergence, finiteness and rotation of arms near the origin. -/
theorem lawful_near (ht : 0 < t) : Near (limitField ν U v t) t := by
  have h₀ : ‖(0:Point 2)‖ < t := by rwa [norm_zero]
  have ho : IsOpen {x : Point 2 | ‖x‖ < t} := isOpen_lt continuous_norm continuous_const
  have cA {a : Point 2 → ℝ} (ha : Leg t a) := (continuous_leg W ha).continuousAt (ho.mem_nhds h₀)
  have cJ {a b : Point 2 → ℝ} (ha : Leg t a) (hb : Leg t b) := (continuous_legs W ha hb).continuousAt (ho.mem_nhds h₀)
  have pos {b : Point 2 → ℝ} (hb : Leg t b) (hJ : 0 < (limitField ν U v t).J b b 0) :
      0 < legsValue ν U v b b 0 ∧ 0 < gaze ν U v (fun _ : Unit => b) armLabel fun _ => 0 := by
    rw [field_J h₀] at hJ
    refine ⟨by linarith only [hJ],leg_pos W hb (fun h => ?_) h₀⟩
    have : legsValue ν U v b b 0 = 0 := by
      have := legs_smul (ν := ν) (U := U) (v := v) 0 b b 0
      rw [zero_smul,zero_mul] at this
      nth_rw 1 [h]; exact this
    linarith only [this,hJ]
  refine ⟨fun a b ha hb hJ => ?_,fun b hb hJ K => ?_,fun b hb => lawful_finite W ht hb,fun b Q hQ _ _ y hy hy' => ?_⟩
  · obtain ⟨h₁,h₂⟩ := pos hb hJ
    let R := fun y => (gaze ν U v (fun _ : Unit => a) armLabel fun _ => y)/(gaze ν U v (fun _ : Unit => b) armLabel fun _ => y) +
      2*legsValue ν U v a b y/legsValue ν U v b b y
    have hR : ContinuousAt R 0 := ((cA ha).div (cA hb) h₂.ne').add (((cJ ha hb).const_mul 2).div (cJ hb hb) h₁.ne')
    obtain ⟨δ,hδ,h⟩ := near_zero ht (((cA hb).eventually (lt_mem_nhds h₂)).and (((cJ hb hb).eventually (lt_mem_nhds h₁)).and
      (hR.eventually (gt_mem_nhds (lt_add_one (R 0))))))
    refine ⟨|R 0|+1,δ,by positivity,hδ,fun y hy₀ hy => ?_⟩
    obtain ⟨h₃,h₄,h₅,h₆⟩ := h y hy
    refine (arm_ratio W ha hb h₀ h₃ hy₀.symm h₄ h₅).trans (mul_le_mul_of_nonneg_right ?_ (w_nonneg W hb 0 y))
    exact h₆.le.trans (add_le_add_left (le_abs_self _) 1)
  · obtain ⟨h₁,h₂⟩ := pos hb hJ
    let R := fun y => legsValue ν U v b b y/(4*gaze ν U v (fun _ : Unit => b) armLabel fun _ => y)
    have hR : ContinuousAt R 0 := (cJ hb hb).div ((cA hb).const_mul 4) (by positivity)
    have hR₀ : 0 < R 0 := by positivity
    obtain ⟨δ,hδ,h⟩ := near_zero ht (((cA hb).eventually (lt_mem_nhds h₂)).and (hR.eventually (lt_mem_nhds (half_lt_self hR₀))))
    obtain ⟨δ',hδ',h'⟩ := W.blow (|K|/(R 0/2))
    refine ⟨min δ δ',lt_min hδ hδ',fun y hy₀ hy => ?_⟩
    obtain ⟨h₃,h₄,h₅⟩ := h y (hy.trans (min_le_left ..))
    have h₆ := h' (0-y) (by rw [zero_sub]; exact neg_ne_zero.mpr hy₀) (by rw [zero_sub,norm_neg]; exact hy.trans (min_le_right ..))
    have h₇ := arm_lower W hb h₀ h₃ hy₀.symm
    rw [← arm_integral,← (leg_profile W hb h₃).2] at h₇
    rw [field_w h₀ h₃ hy₀.symm]
    have h₈ : |K| ≤ profile ν (U:Filter ι) v .magnetic (0-y)*(R 0/2) := (div_le_iff₀ (half_pos hR₀)).mp h₆
    have h₉ : 0 ≤ profile ν (U:Filter ι) v .magnetic (0-y) := le_trans (by positivity) h₆
    have k₁ : legsValue ν U v b b y*profile ν (U:Filter ι) v .magnetic (0-y) = R y*(4*gaze ν U v (fun _ : Unit => b) armLabel fun _ => y) *
        profile ν (U:Filter ι) v .magnetic (0-y) := by
      rw [div_mul_cancel₀ _ (by positivity)]
    rw [k₁] at h₇
    have k₂ := mul_le_mul_of_nonneg_left h₅.le h₉
    have k₃ : R y*profile ν (U:Filter ι) v .magnetic (0-y)*(gaze ν U v (fun _ : Unit => b) armLabel fun _ => y) ≤
        gaze ν U v (fun _ : Unit => b) armLabels ![0,y]/2*(gaze ν U v (fun _ : Unit => b) armLabel fun _ => y) := by
      linarith only [h₇]
    have k₄ := le_of_mul_le_mul_right k₃ h₄
    linarith only [k₄,k₂,h₈,le_abs_self K]
  · by_cases hy₀ : y = 0
    · rw [hy₀,Matrix.mulVec_zero,field_w_off fun h => h.2.2 rfl,field_w_off fun h => h.2.2 rfl]
    · have hQy : (0:Point 2) ≠ Q.mulVec y := fun h => hy₀ (turn_injective hQ (h.symm.trans (Matrix.mulVec_zero Q).symm))
      rw [field_w h₀ hy (Ne.symm hy₀),field_w h₀ hy' hQy,arm_turn W hQ b (Ne.symm hy₀),Matrix.mulVec_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
