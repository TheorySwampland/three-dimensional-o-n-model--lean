module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Place

/-! The sites of the ball which are not sound at one scale. After a prefix their mean relative volume
is a power of the relative scale, so a chosen set without sound sites rarely has many sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive
open Budget (dyadicLog IsRecord)
open Height.Wave (Space)
open State (Window Arrival place)
open Relative (Pristine points)
open Relative.Probe (frame)
open Bridge.Prediction (mem_observedSites)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

/-- The sites of the ball which are not sound at the scale 2^j. -/
def shed (S : Arrival) (v j : ℕ) (ρ : ℝ) (r : ↥S.box → ℝ) : Set ↥S.box :=
  {y | y ∈ ball S v ρ ∧ y ∉ sound S j r}

theorem shed_seen (S : Arrival) (v j : ℕ) (ρ : ℝ) : Seen (shed S v j ρ) := fun y =>
  (MeasurableSet.const _).inter (sound_seen S j y).compl

theorem size_union (N : Medium) (B C : Set N.I) : N.size (B ∪ C) ≤ N.size B + N.size C := by
  classical
  rw [Medium.size,Medium.size,Medium.size,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : y ∈ B
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (Set.mem_union_left _ h)]
    exact le_self_add
  · by_cases h' : y ∈ C
    · rw [Set.indicator_of_mem h',Set.indicator_of_mem (Set.mem_union_right _ h')]
      exact le_add_self
    · rw [Set.indicator_of_notMem (show y ∉ B ∪ C from fun hu => Or.elim hu h h')]
      exact zero_le

theorem ratio_rpow {i u v : ℕ} (h : i + u = v) (c : ℝ) :
    ((2:ℝ)^i/2^v)^c = ((2:ℝ)^u)^(-c) := by
  rw [Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),← h,pow_add]
  congr 1
  field_simp

/-- The mean relative volume of the sites which are not sound, after a prefix. -/
theorem shed_mean (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ l, Windows l ρ → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (S : Arrival) (v i u : ℕ) (h : S.Ready M v), Pristine ν S.q (S.panel v) → Record ν p A v →
        3 ≤ v → IsRecord (dyadicLog (boxSum ν)) (5/6) v → i + u = v → 4 ≤ u →
          2*(2:ℝ)^i < (16-ρ)*2^v → ∀ σ : ↥S.box → ℝ≥0∞, mass S.graph σ
            (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
              (fun u r => (medium hν v S h.intact.nonneg).size (shed S v i ρ r) *
                leg S.graph (Adaptive.onPanel S v) u r) S.q ≤
            ENNReal.ofReal (K * ((2:ℝ)^u)^(-γ)) * inflow S v σ := by
  obtain ⟨c₁,hc₁,h₁⟩ := rough_prefix (ρ := ρ) (C := A) hν hp hp' hM hρ hA
  obtain ⟨c₂,C,hc₂,hC,h₂⟩ := axis_mean hν
  refine ⟨min 1 (min c₁ (c₂/2)),lt_min one_pos (lt_min hc₁ (by positivity)),min_le_left _ _,fun l hl => ?_⟩
  set γ := min 1 (min c₁ (c₂/2))
  obtain ⟨K₁,hK₁,hk₁⟩ := h₁ l hl
  obtain ⟨B,hB,hb⟩ := coarse_prefix (C := A) hν hp hp' hM hρ hA hl
  refine ⟨K₁ + (B+32^3*C),by positivity,fun S v i u h hpr hr hv hrec hiu hu hin σ => ?_⟩
  have hq := h.intact.nonneg
  let N := medium hν v S hq
  have hw : NearLeg.width ν p v ≤ A * Qualification.amplitude ν (2^v) :=
    (hr.width v 0 rfl).trans_eq (by rw [pow_zero,Real.one_rpow,mul_one])
  have h12 : 12*2^i ≤ 2^v := by
    calc 12*2^i ≤ 2^4*2^i := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2^(4+i) := (pow_add ..).symm
      _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hU : (1:ℝ) ≤ 2^u := one_le_pow₀ one_le_two
  have hε : 0 < ((2:ℝ)^i/2^v)^c₂ := by positivity
  have g₁ := hk₁ S v i h hpr hv hrec hw h12 hin σ
  have g₂ := hb S v h hpr hw (axisWindow S.box i) hC.le hε (coarse_mean hν hM hρ h fun a =>
    h₂ h.intact.origin hq h.intact.upper (frame_box h hM) hpr hv hrec (by omega)
      (ball_panel hρ S v) (fun x hx => axis_frame hin hx) a) σ
  rw [inflow_scale S v σ (by positivity),ratio_rpow hiu] at g₁
  rw [inflow_scale S v σ (by positivity),ratio_rpow hiu,Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity)] at g₂
  have e₁ : ((2:ℝ)^u)^(-c₁) ≤ ((2:ℝ)^u)^(-γ) := Real.rpow_le_rpow_of_exponent_le hU
    (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _)))
  have e₂ : ((2:ℝ)^u)^(-c₂*(1/2)) ≤ ((2:ℝ)^u)^(-γ) := Real.rpow_le_rpow_of_exponent_le hU (by
    have : γ ≤ c₂/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith)
  have hm₁ (w : ↥S.box) : Measurable fun r => N.size (coarse S v (ring S.box i) ρ r) *
      leg S.graph (Adaptive.onPanel S v) w r :=
    (size_measurable N (coarse_seen S v _ ρ)).mul (measurable_leg S.graph _ w)
  calc _ ≤ mass S.graph σ (l.map N.mark : List (↥S.box → ℝ≥0∞)) (fun w r =>
        N.size (coarse S v (ring S.box i) ρ r) * leg S.graph (Adaptive.onPanel S v) w r +
        N.size (coarse S v (axisWindow S.box i) ρ r) * leg S.graph (Adaptive.onPanel S v) w r) S.q := by
        refine mass_mono S.graph hq fun w r _ _ => ?_
        rw [← add_mul]
        refine mul_le_mul' ((size_mono N fun y hy => ?_).trans (size_union N _ _)) le_rfl
        exact (sound_compl (mem_ball.mp hy.1) hy.2).symm
    _ ≤ ENNReal.ofReal (K₁ * ((2:ℝ)^u)^(-c₁)) * inflow S v σ +
        ENNReal.ofReal ((B+32^3*C) * ((2:ℝ)^u)^(-c₂*(1/2))) * inflow S v σ := by
        rw [mass_add S.graph hm₁]
        exact add_le_add g₁ g₂
    _ ≤ _ := by
        rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [add_mul K₁]
        exact add_le_add (mul_le_mul_of_nonneg_left e₁ hK₁.le)
          (mul_le_mul_of_nonneg_left e₂ (by positivity))

/-- The event of many sites costs the relative volume. -/
theorem crowd_size (N : Medium) (P : (N.I → ℝ) → Set N.I) {n : ℕ} (hn : 1 ≤ n) (r : N.I → ℝ) :
    crowd P n r ≤ ENNReal.ofReal (N.volume/n) * N.size (P r) := by
  classical
  have hV := N.volume_pos
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  unfold crowd
  split_ifs with h
  · have hs := size_card N Finset.univ (P r) fun x _ => Finset.mem_coe.mpr (Finset.mem_univ x)
    rw [hs,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_div_comm,mul_comm N.volume,mul_div_mul_right _ _ hV.ne',one_le_div hn₀]
    exact_mod_cast h.le
  · exact zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
