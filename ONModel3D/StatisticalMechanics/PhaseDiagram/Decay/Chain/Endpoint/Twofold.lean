module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Doubled

/-! The mean of the third moment with two marks of one scale. Far from the diagonal the limit
is integrated, near the diagonal the loss is integrated over the sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b : Space} {κ δ ε : ℝ} {L n : ℕ}

theorem four_norms {b x y z : Space} (h : ‖x‖ ≤ ‖b‖ ∧ ‖y‖ ≤ ‖b‖ ∧ ‖z‖ ≤ ‖b‖) :
    ‖x‖ * ‖y‖ * ‖z‖ * ‖b‖ ≤ ‖b‖ ^ 4 := by
  obtain ⟨h1,h2,h3⟩ := h
  calc _ ≤ ‖b‖ * ‖b‖ * ‖b‖ * ‖b‖ := by gcongr
    _ = _ := by ring

/-- The part near the diagonal. -/
theorem near_mean (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hS : Staged q₀ b κ δ ε L n) {s k : Fin n} (hsk : s ≠ k) (hk : (k : ℕ) ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ R : ℕ in atTop,
      ∫ w, (if ‖w.2.1 - w.2.2‖ < ρ then tripleWeight i j ν R b w else 0) ∂(shellLaw q₀ κ δ s).prod
        ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ k)) ≤ 1 := by
  have hε := hS.pos
  obtain ⟨L',hL'⟩ := exists_nat_ge (max (‖b‖ + 1) (6 * ε))
  have hL1 : ‖b‖ + 1 ≤ L' := (le_max_left _ _).trans hL'
  have hL2 : 6 * ε ≤ 2 * L' := by
    have := (le_max_right _ _).trans hL'
    linarith
  have hL3 : 1 ≤ L' := by
    have : (1:ℝ) ≤ L' := by linarith [norm_nonneg b]
    exact_mod_cast this
  obtain ⟨C₂,hC₂,h2⟩ := cost_close h hij hf (by positivity : 0 < 6 * ε) (norm_nonneg b) hL1 hL2
  obtain ⟨C₃,hC₃,h3⟩ := close_mass hL3
  obtain ⟨D,hD⟩ := (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space)
    (2 * ‖q₀‖)) fun z hz => mem_closedBall_zero_iff.mpr (shellDensity_support hS.steps
      (k := (k : ℕ)) hz)).exists_bound_of_continuous (continuous_density q₀ κ δ k)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let A := ‖b‖ ^ 4 * C₂ * D * C₃
  have hA : 0 ≤ A := by positivity
  refine ⟨(1 / (A + 1)) ^ 2,by positivity,?_⟩
  set ρ := (1 / (A + 1)) ^ 2
  have hρ : √ρ = 1 / (A + 1) := Real.sqrt_sq (by positivity)
  filter_upwards [h2,h3 ρ (by positivity)] with R h4 h5
  let G (y z : Space) : ℝ := if ‖y - z‖ < ρ then closeLoss L' R y z else 0
  have hG0 (y z : Space) : 0 ≤ G y z := by
    simp only [G]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  let P := (shellLaw q₀ κ δ s).prod ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ k))
  have hc := Tensor.measurable_corner R
  have mG : Measurable fun p : Space × Space => G p.1 p.2 := by
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) ?_ measurable_const
    have e1 : (fun p : Space × Space => closeLoss L' R p.1 p.2) = (fun t : Site × Site =>
        Decay.Far.loss (L' * R) (max 1 (QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.radius
          (t.1 - t.2))) ^ 2) ∘ fun p => (Tensor.corner R p.1,Tensor.corner R p.2) := rfl
    rw [e1]
    exact (measurable_of_countable _).comp ((hc.comp measurable_fst).prodMk (hc.comp measurable_snd))
  obtain ⟨B,hB⟩ : ∃ B : ℝ, ∀ y z, G y z ≤ B := by
    refine ⟨((4 * ((L' * R : ℕ) : ℝ)) ^ (5 / 4 : ℝ)) ^ 2,fun y z => ?_⟩
    simp only [G]
    split_ifs
    · unfold closeLoss Decay.Far.loss
      gcongr
      refine div_le_self (by positivity) ?_
      exact_mod_cast le_max_left _ _
    · positivity
  have iG : Integrable (fun w : Space × Space × Space => ‖b‖ ^ 4 * C₂ * G w.2.1 w.2.2) P :=
    .of_bound ((mG.comp measurable_snd).const_mul _).aestronglyMeasurable (‖b‖ ^ 4 * C₂ * B)
      (.of_forall fun w => by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hG0 _ _))]
        gcongr
        exact hB _ _)
  have iF := (triple_integrable hS.steps h hij R s k k).indicator (s := {w | ‖w.2.1 - w.2.2‖ < ρ})
    (measurableSet_lt (by fun_prop) measurable_const)
  have e1 : ∫ w, (if ‖w.2.1 - w.2.2‖ < ρ then tripleWeight i j ν R b w else 0) ∂P ≤
      ∫ w, ‖b‖ ^ 4 * C₂ * G w.2.1 w.2.2 ∂P := by
    refine integral_mono_ae iF iG ?_
    filter_upwards [twinned hS.steps s k] with w hw
    change (if ‖w.2.1 - w.2.2‖ < ρ then tripleWeight i j ν R b w else 0) ≤ _
    have hl := hw.loosely hS hsk hk
    simp only [G]
    split_ifs with h6
    · have h7 := h4 b w.1 w.2.1 w.2.2 hl
      have h8 := cost_nonneg h hij R 0 b w.1 w.2.1 w.2.2
      calc tripleWeight i j ν R b w ≤ ‖b‖ ^ 4 * (C₂ * closeLoss L' R w.2.1 w.2.2) :=
            mul_le_mul (four_norms hl.size.2) h7 h8 (by positivity)
        _ = _ := by ring
    · simp
  refine e1.trans (iterated_le iG fun x y => ?_)
  rw [integral_const_mul,shell_density hS.steps]
  have iV : Integrable (G y) := by
    have h6 : Integrable ((Metric.ball y ρ).indicator fun _ : Space => B) :=
      (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne (by simp))
    refine h6.mono' (mG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hG0 y z)]
    by_cases h7 : ‖y - z‖ < ρ
    · rw [Set.indicator_of_mem (by rwa [Metric.mem_ball,dist_comm,dist_eq_norm])]
      exact hB y z
    · rw [Set.indicator_of_notMem (by rwa [Metric.mem_ball,dist_comm,dist_eq_norm])]
      simp only [G,h7,ite_false]
      exact le_rfl
  have h6 : ∫ z, shellDensity q₀ κ δ k z * G y z ≤ D * (C₃ * √ρ) := by
    calc _ ≤ ∫ z, D * G y z := by
          refine integral_mono_of_nonneg (.of_forall fun z =>
            mul_nonneg (shellDensity_nonneg hS.steps k z) (hG0 y z)) (iV.const_mul D)
              (.of_forall fun z => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hD z)) (hG0 y z))
      _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (h5 y) hD0
  calc _ ≤ ‖b‖ ^ 4 * C₂ * (D * (C₃ * √ρ)) := by gcongr
    _ = A * √ρ := by ring
    _ ≤ 1 := by
        rw [hρ,mul_one_div,div_le_one (by positivity)]
        linarith

/-- The mean with two marks of one scale. -/
theorem twin_mean (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q₀ b : Space) (κ δ ε : ℝ) (L n : ℕ), Staged q₀ b κ δ ε L n →
      ∀ s k : Fin n, s ≠ k → (k : ℕ) ≠ 0 → ∀ᶠ R in atTop,
        ∫ w, tripleWeight i j ν R b w ∂(shellLaw q₀ κ δ s).prod
          ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ k)) ≤ C := by
  obtain ⟨C₁,hC₁,h1⟩ := cost_same h hij hf
  obtain ⟨K,hK,h2⟩ := crowding_mean
  refine ⟨C₁ * K + 2,by positivity,fun q₀ b κ δ ε L n hS s k hsk hk => ?_⟩
  obtain ⟨ρ,hρ,h3⟩ := near_mean h hij hf hS hsk hk
  have hε := hS.pos
  have hr := hS.steps.rung_pos k
  let e := min ε (ρ / 6)
  have he : 0 < e := by positivity
  have heε : e ≤ ε := min_le_left _ _
  have heρ : 6 * e ≤ ρ := by linarith [min_le_right ε (ρ / 6)]
  obtain ⟨M,hM,hu⟩ := cost_uniform h hij hf he L
  let P := (shellLaw q₀ κ δ s).prod ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ k))
  have mS : MeasurableSet {w : Space × Space × Space | ‖w.2.1 - w.2.2‖ < ρ} :=
    measurableSet_lt (by fun_prop) measurable_const
  let G (w : Space × Space × Space) : ℝ := if ‖w.2.1 - w.2.2‖ < ρ then 0 else
    C₁ * crowding (rung κ δ k) w.2.1 w.2.2
  have mc : Measurable fun w : Space × Space × Space => crowding (rung κ δ k) w.2.1 w.2.2 := by
    unfold crowding
    fun_prop
  have mG : Measurable G := Measurable.ite mS measurable_const (mc.const_mul _)
  have c0 (y z : Space) : 0 ≤ crowding (rung κ δ k) y z := by unfold crowding; positivity
  have bG : ∀ w, |G w| ≤ C₁ * (1 + rung κ δ k * ρ⁻¹ + (rung κ δ k * ρ⁻¹) ^ 2) := fun w => by
    simp only [G]
    split_ifs with h4
    · rw [abs_zero]
      positivity
    · rw [abs_of_nonneg (mul_nonneg hC₁.le (c0 _ _))]
      have h5 : ‖w.2.1 - w.2.2‖⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ (not_lt.mp h4)
      unfold crowding
      gcongr
  have h4 := expect_le (P := P) (S := {w | Twinned b κ δ s k w})
    (F := fun R w => if ‖w.2.1 - w.2.2‖ < ρ then 0 else tripleWeight i j ν R b w) (G := fun _ => G)
    (M := ‖b‖ ^ 4 * M) (twinned hS.steps s k)
    (fun R => Measurable.ite mS measurable_const (measurable_tripleWeight R b)) (fun _ => mG) (by
      filter_upwards [hu] with R hR w hw
      split_ifs with h5
      · rw [abs_zero]
        positivity
      · have hl := Twinned.loosely hw hS hsk hk
        have h6 := hR 0 b w.1 w.2.1 w.2.2 (hl.wide he heε (heρ.trans (not_lt.mp h5)) hS.box)
        rw [tripleWeight,abs_mul,abs_of_nonneg (by positivity)]
        exact mul_le_mul (four_norms hl.size.2) h6 (abs_nonneg _) (by positivity))
    (.of_forall fun R w _ => bG w) (fun w hw η hη => by
      by_cases h5 : ‖w.2.1 - w.2.2‖ < ρ
      · simp only [G,h5,ite_true]
        exact .of_forall fun R => by linarith
      · simp only [G,h5,ite_false]
        have hl := Twinned.loosely hw hS hsk hk
        exact h1 b w.1 w.2.1 w.2.2 e δ (rung κ δ k) L he
          (Twinned.aside hw hS.steps (fun e => hsk (Fin.ext e)) hk)
            (Twinned.posed hw hS.steps hl he heε (heρ.trans (not_lt.mp h5)) hS.box) η hη) one_pos
  have h5 : ∫ w, G w ∂P ≤ C₁ * K := by
    refine iterated_le (.of_bound mG.aestronglyMeasurable _ (.of_forall bG)) fun x y => ?_
    obtain ⟨i1,h6⟩ := h2 q₀ b κ δ k hS.steps y
    calc _ ≤ ∫ z, C₁ * crowding (rung κ δ k) y z ∂shellLaw q₀ κ δ k := by
          refine integral_mono_of_nonneg (.of_forall fun z => ?_) (i1.const_mul C₁) (.of_forall fun z => ?_)
          · change 0 ≤ if ‖y - z‖ < ρ then 0 else C₁ * crowding (rung κ δ k) y z
            split_ifs
            · exact le_rfl
            · exact mul_nonneg hC₁.le (c0 _ _)
          · change (if ‖y - z‖ < ρ then 0 else C₁ * crowding (rung κ δ k) y z) ≤ _
            split_ifs
            · exact mul_nonneg hC₁.le (c0 _ _)
            · exact le_rfl
      _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left h6 hC₁.le
  filter_upwards [h3,h4] with R h6 h7
  have iF := triple_integrable hS.steps h hij R s k k
  have e1 : ∫ w, tripleWeight i j ν R b w ∂P =
      ∫ w, (if ‖w.2.1 - w.2.2‖ < ρ then tripleWeight i j ν R b w else 0) ∂P +
        ∫ w, (if ‖w.2.1 - w.2.2‖ < ρ then 0 else tripleWeight i j ν R b w) ∂P := by
    rw [← integral_add]
    · refine integral_congr_ae (.of_forall fun w => ?_)
      simp only
      split_ifs <;> simp
    · exact iF.indicator mS
    · refine (iF.indicator mS.compl).congr (.of_forall fun w => ?_)
      by_cases h8 : ‖w.2.1 - w.2.2‖ < ρ <;> simp [Set.indicator,h8]
  change ∫ w, tripleWeight i j ν R b w ∂P ≤ _
  rw [e1]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
