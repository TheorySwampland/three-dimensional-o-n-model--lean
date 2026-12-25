module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Mean
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The main part `-average ρ Q + D ρ ^ j` of the decreasing amplitude, its
step, its value at the centre and its size, arrival/radial.md, section 递减列. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

open Filter
open scoped Topology

variable {a e Q F d : ℕ → ℝ} {l : ℕ} {ρ : ℝ}

/-- The step of `-average ρ Q + C ρ ^ j` is comparable with the averaged energy. -/
theorem step_bound (h0 : 0 < ρ) (hρ1 : ρ < 1) {B : ℝ} (heB : ∀ i, |e i| ≤ B)
    (he0 : 1 ≤ e 0) (he : ∀ i, 0 ≤ e i) (hQ : ∀ i, |Q i| ≤ B)
    (hZ : ∃ C, ∀ i, |Q (i+1) - Q i| ≤ C * e i)
    (h3 : ∃ δ > 0, ∃ C, ∀ j, δ * average ρ e j - C * ρ^j ≤
      average ρ (fun i => Q (i+1) - Q i) j) :
    ∃ m : ℕ → ℝ, ∃ D, 0 ≤ D ∧ (∀ j, m j = -average ρ Q j + D * ρ^j) ∧
      ∃ δ > 0, ∃ K, 0 ≤ K ∧ ∀ j, δ * average ρ e j ≤ m j - m (j+1) ∧
        m j - m (j+1) ≤ K * average ρ e j := by
  obtain ⟨C, hZ⟩ := hZ
  obtain ⟨δ, hδ, C₁, h3⟩ := h3
  have hq : 0 < 1 - ρ := by linarith
  have hpow (j) : ρ^j ≤ average ρ e j := by
    have h := le_average h0.le hρ1 he heB 0 j
    simp only [Nat.dist_zero_left] at h
    exact (le_mul_of_one_le_right (pow_nonneg h0.le j) he0).trans h
  have hC : 0 ≤ C := by
    by_contra hc
    nlinarith [abs_nonneg (Q 1 - Q 0), hZ 0]
  have hstep (j) : average ρ Q (j+1) - average ρ Q j =
      ρ^(j+1) * Q 0 + average ρ (fun i => Q (i+1) - Q i) j := by
    rw [average_step h0.le hρ1 hQ j]
    have h := average_add h0.le hρ1 (f := fun i => Q (i+1) - Q i) (g := Q)
      (fun i => (abs_sub _ _).trans (add_le_add (hQ _) (hQ _))) hQ j
    simp only [sub_add_cancel] at h
    rw [h]
    ring
  have hup (j) : average ρ (fun i => Q (i+1) - Q i) j ≤ C * average ρ e j := by
    rw [← average_mul]
    refine average_mono (C := 2*B + C*B) h0.le hρ1 (fun i => ?_) (fun i => ?_)
      (fun i => (le_abs_self _).trans (hZ i)) j
    · have hB := (abs_nonneg _).trans (hQ 0)
      refine (abs_sub _ _).trans ?_
      nlinarith [hQ (i+1), hQ i, mul_nonneg hC hB]
    · have hB := (abs_nonneg _).trans (hQ 0)
      rw [abs_mul, abs_of_nonneg hC]
      nlinarith [mul_le_mul_of_nonneg_left (heB i) hC]
  let D := (|C₁| + |Q 0|) / (1-ρ)
  have hD : 0 ≤ D := by positivity
  have hD' : D * (1-ρ) = |C₁| + |Q 0| := div_mul_cancel₀ _ hq.ne'
  refine ⟨fun j => -average ρ Q j + D * ρ^j, D, hD, fun _ => rfl, δ, hδ,
    C + |Q 0| + D, by positivity, fun j => ?_⟩
  have hP := pow_nonneg h0.le j
  have hP' := mul_le_of_le_one_right hP hρ1.le
  have hid : -average ρ Q j + D * ρ^j - (-average ρ Q (j+1) + D * ρ^(j+1)) =
      average ρ (fun i => Q (i+1) - Q i) j + ρ^j * ρ * Q 0 + (|C₁| + |Q 0|) * ρ^j := by
    rw [← hD']
    linear_combination hstep j
  have ha : |ρ^j * ρ * Q 0| ≤ ρ^j * |Q 0| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hP h0.le)]
    exact mul_le_mul_of_nonneg_right hP' (abs_nonneg _)
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  constructor
  · rw [hid]
    nlinarith [h3 j, mul_le_mul_of_nonneg_right (le_abs_self C₁) hP]
  · have hs : -average ρ Q j + D * ρ^j - (-average ρ Q (j+1) + D * ρ^(j+1)) ≤
        average ρ (fun i => Q (i+1) - Q i) j + |Q 0| * ρ^j + D * ρ^j := by
      have h1 := mul_nonneg hD (pow_nonneg h0.le (j+1))
      have h2 : ρ^(j+1) * Q 0 ≤ ρ^j * |Q 0| := by rw [pow_succ]; exact ha2
      linarith [hstep j]
    refine hs.trans ?_
    nlinarith [hup j, mul_le_mul_of_nonneg_left (hpow j) (abs_nonneg (Q 0)),
      mul_le_mul_of_nonneg_left (hpow j) hD]

private theorem mean_le {x u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : x^2 ≤ 4*u*v) :
    x ≤ u + v :=
  (le_abs_self x).trans (abs_le_of_sq_le_sq (h.trans (by nlinarith [sq_nonneg (u-v)]))
    (add_nonneg hu hv))

/-- The value at the centre up to the averaged energy. -/
theorem centre_bound (h0 : 0 < ρ) (hρ1 : ρ < 1) {B D K : ℝ} {m : ℕ → ℝ} (heB : ∀ i, |e i| ≤ B)
    (he0 : 1 ≤ e 0) (he : ∀ i, 0 ≤ e i) (hQ : ∀ i, |Q i| ≤ B) (hK : 0 ≤ K)
    (hm : ∀ j, m j = -average ρ Q j + D * ρ^j)
    (hs : ∀ j, 0 ≤ m j - m (j+1) ∧ m j - m (j+1) ≤ K * average ρ e j) :
    ∃ L, 0 ≤ L ∧ ∀ j, |m j + (1+ρ)/(1-ρ) * Q j| ≤ L * average ρ e j := by
  have hq : 0 < 1 - ρ := by linarith
  have hH (j) := average_nonneg h0.le he j
  refine ⟨K/(1-ρ)^2 + |m 0 + (1+ρ)/(1-ρ) * Q 0|, by positivity, fun j => ?_⟩
  rw [add_mul]
  rcases j with _ | j
  · have h1 : 1 ≤ average ρ e 0 := by
      simpa using he0.trans (by simpa using le_average h0.le hρ1 he heB 0 0)
    have h2 := mul_nonneg (div_nonneg hK (sq_nonneg (1-ρ))) (hH 0)
    have h3 := le_mul_of_one_le_right (abs_nonneg (m 0 + (1+ρ)/(1-ρ) * Q 0)) h1
    linarith
  · have hid : m (j+1) + (1+ρ)/(1-ρ) * Q (j+1) =
        ρ * ((m j - m (j+1)) - (m (j+1) - m (j+2))) / (1-ρ)^2 := by
      have h := average_second h0.le hρ1 hQ j
      rw [eq_div_iff (pow_pos hq 2).ne']
      have hc : (1+ρ)/(1-ρ) * (1-ρ)^2 = 1-ρ^2 := by field_simp; ring
      rw [add_mul, mul_right_comm, hc, hm, hm, hm]
      linear_combination -h
    have hback : ρ * average ρ e j ≤ average ρ e (j+1) := by
      have h := average_shift h0 hρ1 he heB (j+1) j
      rwa [show Nat.dist (j+1) j = 1 by simp [Nat.dist], pow_one] at h
    have hl : |ρ * ((m j - m (j+1)) - (m (j+1) - m (j+2)))| ≤ K * average ρ e (j+1) := by
      have h1 := mul_le_mul_of_nonneg_left (hs j).2 h0.le
      have h2 := mul_le_mul_of_nonneg_left hback hK
      have h3 := mul_nonneg h0.le (hs j).1
      have h4 := mul_nonneg h0.le (hs (j+1)).1
      have h5 := mul_le_of_le_one_left (hs (j+1)).1 hρ1.le
      have h6 := (hs (j+1)).2
      rw [abs_le]
      constructor <;> nlinarith
    rw [hid, abs_div, abs_of_pos (pow_pos hq 2), div_mul_eq_mul_div]
    have h7 := mul_nonneg (abs_nonneg (m 0 + (1+ρ)/(1-ρ) * Q 0)) (hH (j+1))
    linarith [div_le_div_of_nonneg_right hl (sq_nonneg (1-ρ))]

/-- The main part is nonnegative and comparable with the smoothed amplitude. -/
theorem comparison (h0 : 0 < ρ) (hρ1 : ρ < 1) (ha : ∀ i, 0 < a i) (hen : ∀ i, 0 ≤ e i)
    {C₀ B α E D δ : ℝ} {m : ℕ → ℝ} (haB : ∀ i, |a i| ≤ C₀) (hB : 0 ≤ B) (hα : 0 < α)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hδ : 0 < δ) (hQ : ∀ i, |Q i| ≤ α * C₀ + E * B + C₀)
    (hT : ∀ j, 0 ≤ transfer l a e j ∧ transfer l a e j ≤ B ∧
      average ρ (transfer l a e) j ^ 2 ≤ B * (average ρ a j * average ρ e j))
    (h6 : ∀ i, |Q i + α * a i| ≤ E * transfer l a e i)
    (hm : ∀ j, m j = -average ρ Q j + D * ρ^j)
    (hs : ∀ j, δ * average ρ e j ≤ m j - m (j+1)) :
    Antitone m ∧ (∀ j, 0 ≤ m j) ∧ (∃ C, 0 ≤ C ∧ ∀ j, average ρ a j ≤ C * m j) ∧
      ∃ C, 0 ≤ C ∧ ∀ j, m j ≤ C * average ρ a j := by
  have hq : 0 < 1 - ρ := by linarith
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (haB 0)
  have hA (j) : 0 < average ρ a j := (ha j).trans_le (by
    simpa [Nat.dist_self] using le_average h0.le hρ1 (fun i => (ha i).le) haB j j)
  have hH (j) := average_nonneg h0.le hen j
  -- the averages of the axial amplitude and of the second moment
  have hav (j) : |average ρ Q j + α * average ρ a j| ≤ E * average ρ (transfer l a e) j := by
    have hTa (i) : |transfer l a e i| ≤ B := by rw [abs_of_nonneg (hT i).1]; exact (hT i).2.1
    have haa (i) : |α * a i| ≤ α * C₀ := by
      rw [abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left (haB i) hα.le
    rw [← average_mul, ← average_mul, ← average_add h0.le hρ1 hQ haa]
    have h1 (i) : |Q i + α * a i| ≤ E * B :=
      (h6 i).trans (mul_le_mul_of_nonneg_left (hT i).2.1 hE)
    have h2 (i) : |E * transfer l a e i| ≤ E * B := by
      rw [abs_mul, abs_of_nonneg hE]; exact mul_le_mul_of_nonneg_left (hTa i) hE
    have h3 (i) : |-1 * (E * transfer l a e i)| ≤ E * B := by
      rw [neg_one_mul, abs_neg]; exact h2 i
    refine abs_le.mpr ⟨?_, average_mono h0.le hρ1 h1 h2 (fun i => (abs_le.mp (h6 i)).2) j⟩
    have h4 := average_mono h0.le hρ1 h3 h1
      (fun i => by linarith [(abs_le.mp (h6 i)).1]) j
    rwa [average_mul, neg_one_mul] at h4
  have hyoung {X : ℝ} {j : ℕ} (hX : X^2 ≤ B * (average ρ a j * average ρ e j)) {t : ℝ}
      (ht : 0 < t) : X ≤ t * average ρ a j + B/(4*t) * average ρ e j := by
    refine mean_le (mul_nonneg ht.le (hA j).le) (mul_nonneg (by positivity) (hH j))
      (hX.trans_eq ?_)
    field_simp
  -- the main part is nonnegative in the limit
  have hmA : Antitone m := antitone_nat_of_succ_le fun j => by
    linarith [(hs j), mul_nonneg hδ.le (hH j)]
  have hlow (j) : -(E * average ρ (transfer l a e) j) + α * average ρ a j ≤ m j := by
    rw [hm]
    linarith [(abs_le.mp (hav j)).2, mul_nonneg hD (pow_nonneg h0.le j)]
  have hm0 (j) : 0 ≤ m j := by
    have hbd : BddBelow (Set.range m) := by
      refine ⟨-(2/(1-ρ) * (α * C₀ + E * B + C₀)), ?_⟩
      rintro _ ⟨k, rfl⟩
      rw [hm]
      linarith [(abs_le.mp (average_le h0.le hρ1 hQ k)).2, mul_nonneg hD (pow_nonneg h0.le k)]
    have hlim := tendsto_atTop_ciInf hmA hbd
    have hdiff : Tendsto (fun k => (m k - m (k+1)) / δ) atTop (𝓝 0) := by
      simpa using (hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))).div_const δ
    have hH0 : Tendsto (average ρ e) atTop (𝓝 0) :=
      squeeze_zero hH (fun k => (le_div_iff₀' hδ).mpr (hs k)) hdiff
    have hX : Tendsto (average ρ (transfer l a e)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => Real.sqrt (B * (2/(1-ρ) * C₀) * average ρ e k)) atTop
          (𝓝 0) := by
        simpa using (hH0.const_mul (B * (2/(1-ρ) * C₀))).sqrt
      refine squeeze_zero (average_nonneg h0.le fun i => (hT i).1) (fun k => ?_) h1
      refine Real.le_sqrt_of_sq_le ((hT k).2.2.trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (average_le h0.le hρ1 haB k)) (hH k)) hB
    have h2 := (hX.const_mul E).neg
    rw [mul_zero, neg_zero] at h2
    exact (le_of_tendsto_of_tendsto' h2 hlim fun k =>
      (le_add_of_nonneg_right (mul_nonneg hα.le (hA k).le)).trans (hlow k)).trans
        (hmA.le_of_tendsto hlim j)
  have hHm (j) : average ρ e j ≤ m j / δ :=
    (le_div_iff₀' hδ).mpr ((hs j).trans (sub_le_self _ (hm0 _)))
  -- comparison of the amplitudes
  have h1 : ∃ C, 0 ≤ C ∧ ∀ j, average ρ a j ≤ C * m j := by
    obtain ⟨t, ht, hEt⟩ : ∃ t, 0 < t ∧ E * t ≤ α/2 := by
      refine ⟨α / (2*(E+1)), by positivity, ?_⟩
      rw [show E * (α / (2*(E+1))) = α/2 * (E/(E+1)) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    refine ⟨2/α * (1 + E*(B/(4*t))/δ), by positivity, fun j => ?_⟩
    have h1 := (mul_le_mul_of_nonneg_left (hyoung (hT j).2.2 ht) hE).trans_eq
      (show _ = E*t * average ρ a j + E*(B/(4*t)) * average ρ e j by ring)
    have h2 := mul_le_mul_of_nonneg_right hEt (hA j).le
    have h3 := mul_le_mul_of_nonneg_left (hHm j) (show 0 ≤ E*(B/(4*t)) by positivity)
    have h4 : α/2 * average ρ a j ≤ (1 + E*(B/(4*t))/δ) * m j := by
      have h5 : E*(B/(4*t)) * (m j / δ) = E*(B/(4*t))/δ * m j := by ring
      linarith [hlow j]
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith
  have h2 : ∃ C, 0 ≤ C ∧ ∀ j, m j ≤ C * average ρ a j := by
    obtain ⟨t, ht, hEt⟩ : ∃ t, 0 < t ∧ E * (B/(4*t)) ≤ δ/2 := by
      refine ⟨(E*B+1)/(2*δ), by positivity, ?_⟩
      rw [show E * (B/(4*((E*B+1)/(2*δ)))) = δ/2 * ((E*B)/(E*B+1)) by field_simp; ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    refine ⟨2*(α + E*t + D/a 0), by have := ha 0; positivity, fun j => ?_⟩
    have h1 := (mul_le_mul_of_nonneg_left (hyoung (hT j).2.2 ht) hE).trans_eq
      (show _ = E*t * average ρ a j + E*(B/(4*t)) * average ρ e j by ring)
    have h2 := mul_le_mul_of_nonneg_right hEt (hH j)
    have h3 := (le_div_iff₀ hδ).mp (hHm j)
    have h4 : D * ρ^j ≤ D / a 0 * average ρ a j := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (ha 0), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hD
      simpa [Nat.dist_zero_left] using le_average h0.le hρ1 (fun i => (ha i).le) haB 0 j
    have h5 := hm j
    linarith [(abs_le.mp (hav j)).1]
  exact ⟨hmA, hm0, h1, h2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
