module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Joined
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Starred
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Same

/-! The means of the weighted moments over marks of different scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b : Space} {κ δ ε : ℝ} {L n : ℕ}

theorem Stepped.size {q : Fin n → Space} (hq : Stepped q₀ b κ δ q) (h : Steps q₀ b κ δ) (k : Fin n) :
    ‖q k‖ ≤ ‖b‖ := (hq.end_le h k).trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [h.small]))

theorem sway_comm (L : ℕ) (ε : ℝ) (R : ℕ) (p q : Space) :
    sway i j ν L ε R p q = sway i j ν L ε R q p := by
  rw [sway,sway,link_comm,norm_sub_rev]

theorem mass_mean (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hS : Staged q₀ b κ δ ε L n) (s : Fin n) {η : ℝ} (hη : 0 < η) : ∀ᶠ R in atTop,
      ∫ x, massWeight i j ν R b x ∂shellLaw q₀ κ δ s ≤ coefficient i j ν R * (1 + 2 * δ) + η := by
  have hgood := hS.steps.good n
  obtain ⟨M,hM,hu⟩ := mass_uniform h hij hf hS.pos L
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  have hδ := hS.steps.pos
  have hδ' := hS.steps.small
  have mk : Measurable fun q : Fin n → Space => q s := measurable_pi_apply s
  have hnd : [0,1,s.succ.succ].Nodup := by
    have h1 : (1 : Fin (n + 2)) ≠ s.succ.succ := fun h => by
      have := congrArg Fin.val h
      simp at this
    simp [(Fin.succ_ne_zero _).symm,h1]
  have h1 := expect_le (P := stair q₀ κ δ n) (S := {q | Stepped q₀ b κ δ q})
    (F := fun R q => massWeight i j ν R b (q s))
    (G := fun R _ => coefficient i j ν R * (1 + 2 * δ)) (M := ‖b‖ * ‖b‖ * M) (M' := B * (1 + 2 * δ))
    hgood (fun R => (measurable_massWeight R b).comp mk) (fun R => measurable_const) (by
      filter_upwards [hu] with R hR q hq
      rw [massWeight,abs_mul,abs_mul,abs_norm,abs_norm]
      have h6 := hR _ _ _ (hS.wide hq hnd)
      simp only [pinned_zero,pinned_one,pinned_mark] at h6
      have := hq.size hS.steps s
      gcongr) (by
      filter_upwards [hp] with R hR q _
      have := hA.trans_le hR.1
      rw [abs_of_pos (by positivity)]
      gcongr
      exact hR.2) (fun q hq η hη => by
      have hF := hS.posed hq hnd
      have h2 := (posed_mass h hij hf hS.pos hF).const_mul (‖q s‖ * ‖b‖)
      rw [mul_zero] at h2
      have hb : 0 < ‖b‖ := by
        by_contra! h3
        linarith [hS.steps.away,mul_nonpos_of_nonneg_of_nonpos hδ.le h3,hS.steps.base,hS.steps.top]
      have hx : 0 < ‖q s‖ := (hS.steps.rung_pos s).trans_le (hq.low hS.steps s)
      have h3 := (abs_le.mp (far_ratio (by linarith) hb (hq.end_le hS.steps s))).2
      filter_upwards [h2.eventually_le_const hη,hp] with R h4 h5
      have hα := hA.trans_le h5.1
      have h6 : ‖q s‖ * ‖b‖ * (coefficient i j ν R * (‖(0:Space) - q s‖⁻¹ * ‖b - q s‖⁻¹)) =
          coefficient i j ν R * (‖b‖ * ‖b - q s‖⁻¹) := by
        rw [zero_sub,norm_neg]
        field_simp
      have h7 : coefficient i j ν R * (‖b‖ * ‖b - q s‖⁻¹) ≤ coefficient i j ν R * (1 + 2 * δ) := by
        gcongr
        linarith
      simp only [pinned_zero,pinned_one,pinned_mark] at h4
      rw [mul_sub,h6] at h4
      rw [massWeight]
      linarith) hη
  filter_upwards [h1] with R hR
  rw [expect_one s (measurable_massWeight R b)] at hR
  simpa using hR

/-- The mean of the second moment. -/
theorem pair_mean (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q₀ b : Space) (κ δ ε : ℝ) (L n : ℕ), Staged q₀ b κ δ ε L n →
      ∀ s k : Fin n, s ≠ k → ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
        coefficient i j ν R ^ 2 * |swayed i j ν L ε (stair q₀ κ δ n) R (min s k)| - C * δ - η ≤
          ∫ w, pairWeight i j ν R b w ∂(shellLaw q₀ κ δ s).prod (shellLaw q₀ κ δ k) := by
  obtain ⟨C₁,hC₁,h1⟩ := swing_point h hij hf
  obtain ⟨C₂,hC₂,h2⟩ := sway_expect h hij hf
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  have hB : 0 < B := by
    obtain ⟨R,h3,h4⟩ := hp.exists
    linarith
  refine ⟨C₁ + B ^ 2 * C₂,by positivity,fun q₀ b κ δ ε L n hS s k hsk η hη => ?_⟩
  have hgood := hS.steps.good n
  obtain ⟨M,hM,hu⟩ := sway_uniform h hij hf hS.pos L
  obtain ⟨M',hM',hu'⟩ := swing_uniform h hij hf hS.pos L
  have mk (k : Fin n) : Measurable fun q : Fin n → Space => q k := measurable_pi_apply k
  have hb : 0 < ‖b‖ := by
    by_contra! h3
    linarith [hS.steps.away,mul_nonpos_of_nonneg_of_nonpos hS.steps.pos.le h3,hS.steps.base,
      hS.steps.top]
  have mF (R : ℕ) : Measurable fun q : Fin n → Space =>
      coefficient i j ν R ^ 2 * |sway i j ν L ε R (q s) (q k)| - C₁ * δ :=
    ((measurable_sway L ε R (mk s) (mk k)).abs.const_mul _).sub_const _
  have mG (R : ℕ) : Measurable fun q : Fin n → Space => pairWeight i j ν R b (q s,q k) :=
    (measurable_pairWeight R b).comp ((mk s).prodMk (mk k))
  have h3 := expect_le (P := stair q₀ κ δ n) (S := {q | Stepped q₀ b κ δ q})
    (F := fun R q => coefficient i j ν R ^ 2 * |sway i j ν L ε R (q s) (q k)| - C₁ * δ)
    (G := fun R q => pairWeight i j ν R b (q s,q k)) (M := B ^ 2 * M + |C₁ * δ|)
    (M' := ‖b‖ * ‖b‖ * ‖b‖ * M') hgood mF mG (by
      filter_upwards [hu,hp] with R hR h5 q hq
      have hα := hA.trans_le h5.1
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul,abs_abs,abs_of_pos (by positivity)]
      have := hR _ _ (hS.wide hq (two_nodup hsk))
      gcongr
      · exact h5.2
      · simpa using this) (by
      filter_upwards [hu'] with R hR q hq
      have h6 := hR _ _ _ _ (hS.wide hq (ends_nodup hsk))
      simp only [pinned_zero,pinned_one,pinned_mark] at h6
      have h7 := hq.size hS.steps s
      have h8 := hq.size hS.steps k
      rw [pairWeight,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖q s‖ * ‖q k‖ * ‖b‖),abs_div,abs_abs,
        abs_of_pos (by norm_num : (0:ℝ) < 4)]
      have h9 := (div_le_self (abs_nonneg (swing i j ν R 0 b (q s) (q k)))
        (by norm_num : (1:ℝ) ≤ 4)).trans h6
      change ‖q s‖ * ‖q k‖ * ‖b‖ * (|swing i j ν R 0 b (q s) (q k)| / 4) ≤ _
      gcongr) (fun q hq η hη => by
      have hF := hS.posed hq (ends_nodup hsk)
      have h6 := h1 b (q s) (q k) ε δ L hS.pos hS.steps.small hb (hq.end_le hS.steps s)
        (hq.end_le hS.steps k) (by
          rcases lt_or_gt_of_ne hsk with h7 | h7
          · exact .inr (hq.below hS.steps h7)
          · exact .inl (hq.below hS.steps h7)) hF η hη
      filter_upwards [h6] with R hR
      rw [pairWeight]
      linarith) (half_pos hη)
  have h4 : ∀ᶠ R in atTop, |∫ q, sway i j ν L ε R (q s) (q k) ∂stair q₀ κ δ n -
      swayed i j ν L ε (stair q₀ κ δ n) R (min s k)| ≤ C₂ * δ + η / (2 * B ^ 2) := by
    rcases lt_or_gt_of_ne hsk with h7 | h7
    · rw [min_eq_left h7.le]
      have h8 := h2 q₀ b κ δ ε L n hS k s h7 (η / (2 * B ^ 2)) (by positivity)
      filter_upwards [h8] with R hR
      refine le_of_eq_of_le (congrArg abs (congrArg₂ (· - ·) ?_ ?_)) hR
      · exact integral_congr_ae (.of_forall fun q => by simp only [sway_comm])
      · rfl
    · rw [min_eq_right h7.le]
      exact h2 q₀ b κ δ ε L n hS s k h7 (η / (2 * B ^ 2)) (by positivity)
  filter_upwards [h3,h4,hu,hp] with R h5 h6 h7 h8
  have hα := hA.trans_le h8.1
  rw [expect_pair hsk (measurable_pairWeight R b)] at h5
  have i1 : Integrable (fun q => sway i j ν L ε R (q s) (q k)) (stair q₀ κ δ n) :=
    bounded_integrable (S := {q | Stepped q₀ b κ δ q}) (measurable_sway L ε R (mk s) (mk k)) hgood
      fun q hq => by simpa using h7 _ _ (hS.wide hq (two_nodup hsk))
  have h9 : ∫ q, (coefficient i j ν R ^ 2 * |sway i j ν L ε R (q s) (q k)| - C₁ * δ) ∂stair q₀ κ δ n =
      coefficient i j ν R ^ 2 * ∫ q, |sway i j ν L ε R (q s) (q k)| ∂stair q₀ κ δ n - C₁ * δ := by
    rw [integral_sub (i1.abs.const_mul _) (integrable_const _),integral_const_mul]
    simp
  rw [h9] at h5
  have h10 : |∫ q, sway i j ν L ε R (q s) (q k) ∂stair q₀ κ δ n| ≤
      ∫ q, |sway i j ν L ε R (q s) (q k)| ∂stair q₀ κ δ n := abs_integral_le_integral_abs
  have h11 : |swayed i j ν L ε (stair q₀ κ δ n) R (min s k)| ≤
      ∫ q, |sway i j ν L ε R (q s) (q k)| ∂stair q₀ κ δ n + (C₂ * δ + η / (2 * B ^ 2)) := by
    have := abs_sub_abs_le_abs_sub (swayed i j ν L ε (stair q₀ κ δ n) R (min s k))
      (∫ q, sway i j ν L ε R (q s) (q k) ∂stair q₀ κ δ n)
    rw [abs_sub_comm] at h6
    linarith
  have h12 := mul_le_mul_of_nonneg_left h11 (sq_nonneg (coefficient i j ν R))
  have h13 : coefficient i j ν R ^ 2 * (C₂ * δ + η / (2 * B ^ 2)) ≤ B ^ 2 * C₂ * δ + η / 2 := by
    have hδ := hS.steps.pos
    calc _ ≤ B ^ 2 * (C₂ * δ + η / (2 * B ^ 2)) := by gcongr; exact h8.2
      _ = _ := by field_simp
  rw [mul_add] at h12
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
