module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Weak.Input

/-! Weak bounds at the common stop, including the first failed test.
The extra observation-strength factor is retained outside both gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan.Estimate

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
  {T : Walk μ K} {site : Fin K → ↥(slab s w R)}
  {D : Plan T site m τ} {S : Low.Stop T} {ξ : Record K} {a b δ σ p B ε : ℝ} {c : ℝ}
  (H : D.Estimate S p δ B a b c)
include H

theorem previous_bound (ξ : Record K) (I : Mark R) :
    (D.family S).Previous ξ (S.time ξ - 1) (Nat.sub_le _ _)
      (Lift.test (I.label s w)) a (a/100 * I.size^(δ/2)) := by
  have hm := Low.changes_le ((H.before ξ).moving I)
  have hs := (H.static ξ).marked H.bound H.upper I
  have h₀ := Real.rpow_nonneg I.size_pos.le (δ/2)
  have h₁ := mul_le_mul_of_nonneg_right H.initial h₀
  have h₂ := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
    I.size_pos I.size_le (show δ/2 ≤ δ by linarith [H.mark])) H.bound).trans h₁
  exact ⟨by rw [D.time]; omega,H.pos.le,H.small,mul_nonneg (by linarith [H.pos]) h₀,
    hm.1,hm.2.1,hm.2.2.1,hs.1.trans h₂,hs.2.trans h₂,
    ((H.first_le I).weak ξ).trans h₁,((H.second_le I).weak ξ).trans h₁,
    fun he => H.short ξ he,fun he => ((H.four I he).weak ξ).trans h₁⟩

theorem gap_three (ξ : Record K) (I : Mark R) :
    Low.gapThree ((D.family S).F ξ) D.start (Lift.test (I.label s w)) ≤
      9 * (a/100) * I.size^(δ/2) := by
  have h := H.previous_bound ξ I
  rw [mul_assoc]
  exact h.triple_stop.trans (mul_le_mul_of_nonneg_right (by norm_num) h.bound)

theorem gap_rest (ξ : Record K) (I : Mark R) :
    Low.gapRest ((D.family S).F ξ) (D.g S ξ) site D.start (Lift.test (I.label s w)) ≤
      9 * (a/100) * I.size^(δ/2) := by
  rw [mul_assoc]
  exact (H.previous_bound ξ I).rest_stop

theorem phase (ξ : Record K) {k : ℕ} (hk : 2^k ≤ R+1) :
    Low.phaseCharge (Low.initialPhase ((D.family S).F ξ) D.step D.start (D.g S ξ))
      (Cut.faceCell Cut.slabHeight k) ≤ a * ((2:ℝ)^k)^(-(1/64):ℝ) := by
  let l : Level R := ⟨k,Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hk)⟩
  have hp := (H.before ξ).phase l
  have h₁ := Low.phase_stopped ((D.family S).law.observed ξ) (D.family S).small
    (Nat.sub_le (S.time ξ) 1) (by rw [D.time]; omega) (Cut.faceCell Cut.slabHeight k)
    (mul_nonneg (by linarith [H.pos] : 0 ≤ a/100) (level_pos l).le) hp (H.step ξ l)
  refine h₁.trans ?_
  change 3 * (a/100 * level l) ≤ a * level l
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [H.pos]) (level_pos l).le

theorem static_three (ξ : Record K) (I : Mark R) :
    Low.startThree ((D.family S).F ξ) (Lift.test (I.label s w)) ≤ a * I.size^(9/20:ℝ) :=
  ((H.static ξ).three I).trans (mul_le_mul_of_nonneg_right
    (by linarith [H.pos,H.initial] : b ≤ a) (Real.rpow_nonneg I.size_pos.le _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan.Estimate
end
