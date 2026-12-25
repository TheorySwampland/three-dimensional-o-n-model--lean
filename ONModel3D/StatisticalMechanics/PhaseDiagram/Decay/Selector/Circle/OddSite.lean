module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Point

/-! The limit of the inequality with one auxiliary label at points in general position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Filter MeasureTheory Set Function
open scoped Topology
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}
  {f : Fin n → Fin N → ℝ} {g : Fin N → ℝ} {p : Fin n → Space} {o : Fin n} {a : ℕ} {b c : ℝ}

/-- A monotone passage to the limit in `y * (z / (a * y)) ^ a`. -/
theorem ratio_limit {Y Z : ℕ → ℝ} {P Q : ℝ} (hP : 0 < P) (ha : 1 ≤ a) (hY : Tendsto Y atTop (𝓝 P))
    (hZ0 : ∀ᶠ R in atTop, 0 ≤ Z R) (hZ : ∀ δ : ℝ, 0 < δ → ∀ᶠ R in atTop, Z R ≤ Q + δ) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ R in atTop, Y R * (Z R / (a * Y R)) ^ a ≤ P * (Q / (a * P)) ^ a + η := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  let G (z y : ℝ) : ℝ := y * (z / (a * y)) ^ a
  have hG (z : ℝ) : ContinuousAt (fun y => G z y) P :=
    continuousAt_id.mul ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_pos ha' hP).ne').pow a)
  have hG' : Continuous fun z => G z P := continuous_const.mul ((continuous_id.div_const _).pow a)
  obtain ⟨δ, hδ, hδG⟩ : ∃ δ : ℝ, 0 < δ ∧ G (Q + δ) P < G Q P + η := by
    have h1 : ContinuousAt (fun δ : ℝ => G (Q + δ) P) 0 :=
      (hG'.comp (continuous_const.add continuous_id)).continuousAt
    have h2 : (fun δ : ℝ => G (Q + δ) P) 0 < G Q P + η := by
      simp only [add_zero]
      exact lt_add_of_pos_right _ hη
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (gt_mem_nhds h2))
    exact ⟨ε / 2, by positivity, h3 (by
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
      linarith)⟩
  filter_upwards [hZ0, hZ δ hδ, hY.eventually (lt_mem_nhds hP),
    ((hG (Q + δ)).tendsto.comp hY).eventually (gt_mem_nhds hδG)] with R h0 h1 h2 h3
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg h0 (mul_pos ha' h2).le)
    (div_le_div_of_nonneg_right h1 (mul_pos ha' h2).le) a) h2.le).trans h3.le

/-- The bound of the double labels at the marks, with the auxiliary point `o`. -/
theorem word_psi_odd (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hL : Low i j ν)
    (hP : Chain.Pinch i j ν) (hα : Chain.Positive i j ν)
    (hb : ∀ᶠ R in atTop, Chain.coefficient i j ν R ≤ b)
    (hf : ∀ l, l ≠ o → ∑ a ∈ Finset.univ.erase i, f l a ^ 2 = 1) (hf0 : f o = 0)
    (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) (hc : 0 < c) (hcf : ∀ k, c ≤ skew i g (f k))
    (hp : Apart p) (ha : 1 ≤ a) (hn : n = 2 * a) (h0 : 0 < pairSum (edge i f p) Finset.univ) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ R : ℕ in atTop, word i j ν R f (fun l => corner R (p l)) (others o) (others o) ≤
      N * (psiOdd b a (edge i f p) o + η) := by
  have hf' : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1 := fun l => by
    by_cases hl : l = o
    · rw [hl, hf0]
      simp
    · exact (hf l hl).le
  let f' := update f o g
  have hu : ∀ l, ∑ a ∈ Finset.univ.erase i, f' l a ^ 2 = 1 := fun l => by
    by_cases hl : l = o
    · simp only [f', hl, update_self, hg]
    · simp only [f', update_of_ne hl, hf l hl]
  obtain ⟨a₀, b₀, ha₀, hab⟩ := id hα
  have hb0 : 0 < b := by
    obtain ⟨R, hR, hR'⟩ := (hb.and hab).exists
    linarith [hR'.1]
  have hw := tendsto_word hL hf' hp Finset.univ
  let x (R : ℕ) (l : Fin n) : Site := corner R (p l)
  -- the three kinds of terms
  have e1 (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ R : ℕ in atTop, ∀ S ∈ (others o).powersetCard 2,
      word i j ν R f (x R) Finset.univ S ≤ b ^ 2 / 2 * seatSum (edge i f p) Finset.univ S + δ := by
    refine (Finset.eventually_all _).mpr fun S hS => ?_
    obtain ⟨hS1, hS2⟩ := Finset.mem_powersetCard.mp hS
    filter_upwards [word_upper h hij hL hP hα hf' hp _ S (Finset.subset_univ S) hS2.le
      (fun l hl => hf l (Finset.ne_of_mem_erase (hS1 hl))) hδ, hb, hab] with R h1 h2 h3
    refine h1.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_
      (seatSum_nonneg (edge_nonneg hf') _ _)) _)
    rw [hS2]
    change Chain.coefficient i j ν R ^ 2 / 2 ≤ b ^ 2 / 2
    have h4 := ha₀.le.trans h3.1
    gcongr
  have e2 (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ R : ℕ in atTop, ∀ v ∈ others o,
      word i j ν R f (x R) (others o) {v} ≤ b / 2 * seatSum (edge i f p) (others o) {v} + δ := by
    refine (Finset.eventually_all _).mpr fun v hv => ?_
    filter_upwards [word_upper h hij hL hP hα hf' hp (others o) {v}
      (Finset.singleton_subset_iff.mpr hv) (by simp) (fun l hl => by
        rw [Finset.mem_singleton.mp hl]
        exact hf v (Finset.ne_of_mem_erase hv)) hδ, hb] with R h1 h2
    refine h1.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_
      (seatSum_nonneg (edge_nonneg hf') _ _)) _)
    rw [Finset.card_singleton]
    change Chain.coefficient i j ν R / 2 ≤ b / 2
    linarith
  have e3 (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ R : ℕ in atTop, ∀ v ∈ others o,
      (c ^ 2)⁻¹ * double i j ν R * word i j ν R f' (x R) Finset.univ {o, v} ≤ δ := by
    refine (Finset.eventually_all _).mpr fun v hv => ?_
    have hvo := Finset.ne_of_mem_erase hv
    set M := b ^ 2 / 2 * seatSum (edge i f' p) Finset.univ {o, v} + 1 with hM
    have hM0 : 0 < M := by
      have := seatSum_nonneg (edge_nonneg (p := p) (i := i) fun l => (hu l).le) Finset.univ {o, v}
      positivity
    have h1 : Tendsto (fun R => (c ^ 2)⁻¹ * double i j ν R * M) atTop (𝓝 0) := by
      simpa using ((tendsto_double h hij).const_mul (c ^ 2)⁻¹).mul_const M
    filter_upwards [word_upper h hij hL hP hα (fun l => (hu l).le) hp _ {o, v}
      (Finset.subset_univ _) (Finset.card_pair hvo.symm).le (fun l _ => hu l) one_pos, hb, hab,
      h1.eventually (gt_mem_nhds hδ)] with R h2 h3 h4 h5
    refine le_trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (mul_nonneg (by positivity)
      ((Growth.profile h hij).double_pos R).le)) h5.le
    refine add_le_add_left (mul_le_mul_of_nonneg_right ?_
      (seatSum_nonneg (edge_nonneg fun l => (hu l).le) _ _)) _
    rw [Finset.card_pair hvo.symm]
    change Chain.coefficient i j ν R ^ 2 / 2 ≤ b ^ 2 / 2
    have h6 := ha₀.le.trans h4.1
    gcongr
  let Z (R : ℕ) : ℝ := ∑ S ∈ (others o).powersetCard 2, word i j ν R f (x R) Finset.univ S +
    ∑ v ∈ others o, (word i j ν R f (x R) (others o) {v} + (c ^ 2)⁻¹ * double i j ν R *
      word i j ν R f' (x R) Finset.univ {o, v})
  have hZ0 (R : ℕ) : 0 ≤ Z R := by
    have hd := ((Growth.profile h hij).double_pos R).le
    refine add_nonneg (Finset.sum_nonneg fun S _ => word_nonneg h hij hf' hd _ _ _)
      (Finset.sum_nonneg fun v _ => add_nonneg (word_nonneg h hij hf' hd _ _ _)
        (mul_nonneg (mul_nonneg (by positivity) hd)
          (word_nonneg h hij (fun l => (hu l).le) hd _ _ _)))
  have hZ (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ R in atTop, Z R ≤ twiceOdd b (edge i f p) o + δ := by
    set A : ℝ := (((others o).powersetCard 2).card : ℝ)
    set B : ℝ := ((others o).card : ℝ)
    have hA : 0 ≤ A := Nat.cast_nonneg _
    have hB : 0 ≤ B := Nat.cast_nonneg _
    have hε : 0 < δ / (A + 2 * B + 1) := by positivity
    filter_upwards [e1 _ hε, e2 _ hε, e3 _ hε] with R h1 h2 h3
    have h4 := Finset.sum_le_sum h1
    have h5 := Finset.sum_le_sum fun v hv => add_le_add (h2 v hv) (h3 v hv)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h4
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h5
    have h6 : (A + 2 * B) * (δ / (A + 2 * B + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    simp only [Z, Finset.sum_add_distrib, twiceOdd]
    simp only [← Finset.mul_sum] at h5 ⊢
    linarith
  have h7 := ratio_limit (a := a) h0 ha hw (.of_forall hZ0) hZ hη
  filter_upwards [h7, hw.eventually (lt_mem_nhds h0)] with R h8 h9
  exact (word_ratio_odd h hij hf' hf0 hg hc hcf R (x R) ha hn h9).trans
    (mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
