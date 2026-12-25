module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Sorted

/-! The mean of the weighted third moment over marks of three different scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b : Space} {κ δ ε : ℝ} {L n : ℕ}

theorem tripleWeight_swap (R : ℕ) (b x y z : Space) :
    tripleWeight i j ν R b (x,y,z) = tripleWeight i j ν R b (y,x,z) := by
  simp only [tripleWeight]
  rw [cost_swap,mul_comm ‖x‖]

theorem tripleWeight_turn (R : ℕ) (b x y z : Space) :
    tripleWeight i j ν R b (x,y,z) = tripleWeight i j ν R b (x,z,y) := by
  simp only [tripleWeight]
  rw [cost_turn,mul_assoc ‖x‖,mul_comm ‖y‖,← mul_assoc ‖x‖]

/-- The third moment for marks in the order of their scales. -/
theorem triple_sorted (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q₀ b : Space) (κ δ ε : ℝ) (L n : ℕ), Staged q₀ b κ δ ε L n →
      ∀ a m c : Fin n, m < a → c < m → ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
        ∫ q, tripleWeight i j ν R b (q a,q m,q c) ∂stair q₀ κ δ n ≤
          coefficient i j ν R ^ 3 * swept i j ν L ε (stair q₀ κ δ n) R m c + C * δ + η := by
  obtain ⟨C₁,hC₁,h1⟩ := cost_point h hij hf
  obtain ⟨C₂,hC₂,h2⟩ := sweep_expect h hij hf
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  have hB : 0 < B := by
    obtain ⟨R,h3,h4⟩ := hp.exists
    linarith
  refine ⟨C₁ + B ^ 3 * C₂,by positivity,fun q₀ b κ δ ε L n hS a m c hma hcm η hη => ?_⟩
  have hgood := hS.steps.good n
  have hca := hcm.trans hma
  have hδ := hS.steps.pos
  obtain ⟨M,hM,hu⟩ := sweep_uniform h hij hf hS.pos L
  obtain ⟨M',hM',hu'⟩ := cost_uniform h hij hf hS.pos L
  have mk (k : Fin n) : Measurable fun q : Fin n → Space => q k := measurable_pi_apply k
  have n1 := three_nodup hma.ne hcm.ne' hca.ne'
  have n2 := ends_three_nodup hma.ne' hca.ne' hcm.ne'
  have mF (R : ℕ) : Measurable fun q : Fin n → Space => tripleWeight i j ν R b (q a,q m,q c) :=
    (measurable_tripleWeight R b).comp ((mk a).prodMk ((mk m).prodMk (mk c)))
  have mG (R : ℕ) : Measurable fun q : Fin n → Space =>
      coefficient i j ν R ^ 3 * sweep i j ν L ε R (q m) (q a) (q c) + C₁ * δ :=
    ((measurable_sweep L ε R (mk m) (mk a) (mk c)).const_mul _).add_const _
  have h3 := expect_le (P := stair q₀ κ δ n) (S := {q | Stepped q₀ b κ δ q})
    (F := fun R q => tripleWeight i j ν R b (q a,q m,q c))
    (G := fun R q => coefficient i j ν R ^ 3 * sweep i j ν L ε R (q m) (q a) (q c) + C₁ * δ)
    (M := ‖b‖ * ‖b‖ * ‖b‖ * ‖b‖ * M') (M' := B ^ 3 * M + C₁ * δ) hgood mF mG (by
      filter_upwards [hu'] with R hR q hq
      have h6 := hR _ _ _ _ _ (hS.wide hq n2)
      simp only [pinned_zero,pinned_one,pinned_mark] at h6
      have h7 := hq.size hS.steps a
      have h8 := hq.size hS.steps m
      have h9 := hq.size hS.steps c
      change |‖q a‖ * ‖q m‖ * ‖q c‖ * ‖b‖ * cost i j ν R 0 b (q a) (q m) (q c)| ≤ _
      rw [abs_mul,abs_of_nonneg (by positivity)]
      gcongr) (by
      filter_upwards [hu,hp] with R hR h5 q hq
      have hα := hA.trans_le h5.1
      have h6 := hR _ _ _ (hS.wide hq n1)
      simp only [pinned_mark] at h6
      refine (abs_add_le _ _).trans (add_le_add ?_ (abs_of_nonneg (by positivity)).le)
      rw [abs_mul,abs_of_pos (by positivity)]
      gcongr
      exact h5.2) (fun q hq η hη => by
      have hF := hS.posed hq n2
      filter_upwards [h1 b (q a) (q m) (q c) ε δ L hS.pos (hq.graded hS.steps hma hcm) hF η hη]
        with R hR
      exact hR) (half_pos hη)
  filter_upwards [h3,h2 q₀ b κ δ ε L n hS a m c hma hcm (η / (2 * B ^ 3)) (by positivity),hu,hp]
    with R h5 h6 h7 h8
  have hα := hA.trans_le h8.1
  have i1 : Integrable (fun q => sweep i j ν L ε R (q m) (q a) (q c)) (stair q₀ κ δ n) :=
    bounded_integrable (S := {q | Stepped q₀ b κ δ q}) (measurable_sweep L ε R (mk m) (mk a) (mk c))
      hgood fun q hq => by simpa using h7 _ _ _ (hS.wide hq n1)
  rw [integral_add (i1.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at h5
  have h9 := mul_le_mul_of_nonneg_left (abs_le.mp h6).2 (pow_pos hα 3).le
  have h10 : coefficient i j ν R ^ 3 * (C₂ * δ + η / (2 * B ^ 3)) ≤ B ^ 3 * C₂ * δ + η / 2 := by
    calc _ ≤ B ^ 3 * (C₂ * δ + η / (2 * B ^ 3)) := by gcongr; exact h8.2
      _ = _ := by field_simp
  rw [mul_sub] at h9
  change ∫ q, tripleWeight i j ν R b (q a,q m,q c) ∂stair q₀ κ δ n ≤ _
  unfold swept
  linarith

/-- The single mark has the smallest scale. -/
theorem triple_low (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q₀ b : Space) (κ δ ε : ℝ) (L n : ℕ), Staged q₀ b κ δ ε L n →
      ∀ s k l : Fin n, k < s → l < s → k ≠ l → ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
        ∫ w, tripleWeight i j ν R b w ∂(shellLaw q₀ κ δ s).prod
          ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l)) ≤
            coefficient i j ν R ^ 3 * swept i j ν L ε (stair q₀ κ δ n) R k l + C * δ + η := by
  obtain ⟨C,hC,h1⟩ := triple_sorted h hij hf
  refine ⟨C,hC,fun q₀ b κ δ ε L n hS s k l hks hls hkl η hη => ?_⟩
  rcases lt_or_gt_of_ne hkl with h2 | h2
  · filter_upwards [h1 q₀ b κ δ ε L n hS s l k hls h2 η hη] with R hR
    rw [← expect_triple hks.ne' hls.ne' hkl (measurable_tripleWeight R b),swept_comm]
    refine le_of_eq_of_le (integral_congr_ae (.of_forall fun q => ?_)) hR
    exact tripleWeight_turn R b _ _ _
  · filter_upwards [h1 q₀ b κ δ ε L n hS s k l hks h2 η hη] with R hR
    rw [← expect_triple hks.ne' hls.ne' hkl (measurable_tripleWeight R b)]
    exact hR

/-- The single mark has the largest scale. -/
theorem triple_high (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q₀ b : Space) (κ δ ε : ℝ) (L n : ℕ), Staged q₀ b κ δ ε L n →
      ∀ s k l : Fin n, s < k → s < l → k ≠ l → ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
        ∫ w, tripleWeight i j ν R b w ∂(shellLaw q₀ κ δ s).prod
          ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l)) ≤
            coefficient i j ν R ^ 3 * swept i j ν L ε (stair q₀ κ δ n) R (min k l) s + C * δ + η := by
  obtain ⟨C,hC,h1⟩ := triple_sorted h hij hf
  refine ⟨C,hC,fun q₀ b κ δ ε L n hS s k l hks hls hkl η hη => ?_⟩
  rcases lt_or_gt_of_ne hkl with h2 | h2
  · rw [min_eq_left h2.le]
    filter_upwards [h1 q₀ b κ δ ε L n hS l k s h2 hks η hη] with R hR
    rw [← expect_triple hks.ne hls.ne hkl (measurable_tripleWeight R b)]
    refine le_of_eq_of_le (integral_congr_ae (.of_forall fun q => ?_)) hR
    simp only
    rw [tripleWeight_turn,tripleWeight_swap,tripleWeight_turn]
  · rw [min_eq_right h2.le]
    filter_upwards [h1 q₀ b κ δ ε L n hS k l s h2 hls η hη] with R hR
    rw [← expect_triple hks.ne hls.ne hkl (measurable_tripleWeight R b)]
    refine le_of_eq_of_le (integral_congr_ae (.of_forall fun q => ?_)) hR
    simp only
    rw [tripleWeight_swap,tripleWeight_turn]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
