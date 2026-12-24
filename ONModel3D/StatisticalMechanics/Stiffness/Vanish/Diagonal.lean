module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Modulus
public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Shift
public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Spread

/-! A regular bounded symbol tends to zero at zero momentum if it decays along
one axis at the scale of the transverse momentum and the plane sums of its
kernel perpendicular to that axis at height `t` are `o(1/t)`. The value at `k`
is compared with the value at a large multiple of `|k|` along the axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish

open Filter Amplitude
open scoped Topology

variable {K : Site → ℝ} {F : Momentum → ℂ} {i : Fin 3} {b : ℕ → ℝ} {A : ℝ}

/-- The local averages at scale `1/n` read a regular symbol up to a small error,
uniformly over the momenta of length at least `r` once `n r` is large. -/
theorem exists_average (hF : MeasureTheory.IntegrableOn F zone) (hr : IsScaleRegular 0 F)
    {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (n : ℕ) (a : Site → ℝ) (r : ℝ) (k : Momentum),
      IsWeight n a → 0 < r → M ≤ n * r → r ≤ size k → (∀ j, |k j| + r ≤ 1) →
        ‖average n a k F - F k‖ ≤ ε := by
  obtain ⟨C, hC⟩ := hr.bound
  obtain ⟨δ, hδ, hm⟩ := hr.modulus (ε / 2) (half_pos hε)
  simp only [pow_zero, one_mul] at hC hm
  let η := min δ 1
  have hη : 0 < η := lt_min hδ one_pos
  let M := 1 + 1500 * |C| / (η * ε)
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨M, hM, fun n a r k ha hr₀ hn hk hk₁ => ?_⟩
  have h₀ : k ≠ 0 := by
    rintro rfl
    have : size 0 = 0 := by simp [size]
    linarith
  have hk₂ (j : Fin 3) : |k j| ≤ 1 := by linarith [hk₁ j]
  refine (norm_average_sub_le ha hF (C := |C|) (ε := ε / 2) (ρ := η * r ^ 2)
    (fun l hl hl₀ => (hC l hl hl₀).trans (le_abs_self C)) (half_pos hε).le (by positivity) h₀ hk₂
    fun l hl => hm k l h₀ hk₂ (fun j => ?_) ?_).trans ?_
  · have hs : size (l - k) ≤ r := by
      refine (sq_le_sq₀ (size_nonneg _) hr₀.le).mp ?_
      rw [size_sq]
      exact hl.trans (mul_le_of_le_one_left (sq_nonneg r) (min_le_right _ _))
    have h₁ := (abs_le_size (l - k) j).trans hs
    have h₂ := abs_add_le (k j) ((l - k) j)
    rw [Pi.sub_apply, add_sub_cancel] at h₂
    rw [Pi.sub_apply] at h₁
    linarith [hk₁ j]
  · refine hl.trans ?_
    rw [← size_sq k]
    exact mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ hr₀.le hk 2) (sq_nonneg r) hδ.le
  · have h₁ : M ≤ (n * r) ^ 2 := by nlinarith
    have hp : 0 < (n * r) ^ 2 := by linarith
    have h₂ : 1500 * |C| ≤ (n * r) ^ 2 * (η * ε) :=
      (div_le_iff₀ (by positivity)).mp ((le_add_of_nonneg_left zero_le_one).trans h₁)
    have h₃ : 750 * |C| / (η * r ^ 2 * (n : ℝ) ^ 2) ≤ ε / 2 := by
      rw [show η * r ^ 2 * (n : ℝ) ^ 2 = η * (n * r) ^ 2 by ring,
        div_le_iff₀ (mul_pos hη hp)]
      nlinarith
    linarith

theorem exists_radius (hF : HasSymbol K 0 F) (hr : IsScaleRegular 0 F) (hK : IsLayered K i b)
    (hb : Tendsto (fun t : ℕ => t * b t) atTop (𝓝 0)) (hA : 0 ≤ A)
    (hd : ∀ k, k ≠ 0 → (∀ j, |k j| ≤ 1) →
      |k i| * ‖F k‖ ≤ A * ∑ j ∈ Finset.univ.erase i, |k j|) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ k, k ≠ 0 → size k ≤ r → ‖F k‖ ≤ ε := by
  obtain ⟨M, hM, ha⟩ := exists_average hF.1 hr (ε := ε / 4) (by positivity)
  let H := 2 + 8 * A / ε
  have hH : 2 ≤ H := le_add_of_nonneg_right (by positivity)
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (eventually_average_shift hF hK hb (η := ε / (8 * M * H)) (by positivity))
  refine ⟨min (1 / (H + 2)) (1 / (m + 1)), lt_min (by positivity) (by positivity),
    fun k h₀ hk => ?_⟩
  have hp := size_pos h₀
  set r := size k with hrd
  have hr₁ : r * (H + 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hk.trans (min_le_left _ _))
  have hr₂ : r * (m + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hk.trans (min_le_right _ _))
  let n := ⌈M / r⌉₊
  have hn₁ : M ≤ n * r := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hn₂ : n * r ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M / r by positivity)
    have h := mul_le_mul_of_nonneg_right this.le hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne'] at h
    nlinarith
  have hnm : m ≤ n := by
    have h : (m : ℝ) * r ≤ n * r := by nlinarith
    exact_mod_cast le_of_mul_le_mul_right h hp
  have hn₀ : 1 ≤ n := by
    have h : (0 : ℝ) < n := pos_of_mul_pos_left (by linarith) hp.le
    exact_mod_cast h
  obtain ⟨a, hw⟩ := exists_weight hn₀
  let l : Momentum := k + Pi.single i (H * r)
  have hli : l i = k i + H * r := by simp [l]
  have hlj (j : Fin 3) (hj : j ≠ i) : l j = k j := by simp [l, hj]
  have hkj (j : Fin 3) : |k j| ≤ r := abs_le_size k j
  have hl₁ : (H - 1) * r ≤ |l i| := by
    refine le_trans ?_ (le_abs_self _)
    rw [hli]
    linarith [(abs_le.mp (hkj i)).1]
  have hl₂ : r ≤ size l := by
    refine le_trans ?_ (hl₁.trans (abs_le_size l i))
    nlinarith
  have hl₃ (j : Fin 3) : |l j| ≤ (H + 1) * r := by
    by_cases hj : j = i
    · subst j
      rw [hli]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (show 0 ≤ H * r by positivity)]
      linarith [hkj i]
    · rw [hlj j hj]
      refine (hkj j).trans ?_
      nlinarith
  have hl₀ : l ≠ 0 := by
    intro h
    have : size l = 0 := by simp [h, size]
    linarith
  have e₁ := ha n a r k hw hp hn₁ le_rfl fun j => by nlinarith [hkj j]
  have e₂ := ha n a r l hw hp hn₁ hl₂ fun j => by linarith [hl₃ j]
  have e₃ : ‖average n a l F - average n a k F‖ ≤ ε / 4 := by
    refine (hm n hnm a hw k (H * r)).trans ?_
    rw [abs_of_nonneg (show 0 ≤ H * r by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    have : ε * H * (n * r) ≤ ε * H * (2 * M) := mul_le_mul_of_nonneg_left hn₂ (by positivity)
    linarith
  have e₄ : ‖F l‖ ≤ ε / 4 := by
    have h₁ := hd l hl₀ fun j => by linarith [hl₃ j]
    have h₂ : ∑ j ∈ Finset.univ.erase i, |l j| ≤ 2 * r := by
      refine (Finset.sum_le_card_nsmul _ _ r fun j hj => ?_).trans_eq ?_
      · rw [hlj j (Finset.ne_of_mem_erase hj)]
        exact hkj j
      · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        simp
    have h₃ : ((H - 1) * ‖F l‖) * r ≤ (2 * A) * r := by
      have := mul_le_mul_of_nonneg_right hl₁ (norm_nonneg (F l))
      have := mul_le_mul_of_nonneg_left h₂ hA
      linarith
    have h₄ := le_of_mul_le_mul_right h₃ hp
    have h₅ : (H - 1) * (ε / 4) = ε / 4 + 2 * A := by
      simp only [H]
      field_simp
      ring
    have h₆ : (H - 1) * ‖F l‖ ≤ (H - 1) * (ε / 4) := by linarith
    exact le_of_mul_le_mul_left h₆ (by linarith)
  have he : F k = F l + (average n a l F - F l) - (average n a l F - average n a k F) -
      (average n a k F - F k) := by ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have := norm_sub_le (F l + (average n a l F - F l)) (average n a l F - average n a k F)
  have := norm_add_le (F l) (average n a l F - F l)
  linarith

theorem tendsto_diagonal (hF : HasSymbol K 0 F) (hr : IsScaleRegular 0 F)
    (hK : IsLayered K i b) (hb : Tendsto (fun t : ℕ => t * b t) atTop (𝓝 0)) (hA : 0 ≤ A)
    (hd : ∀ k, k ≠ 0 → (∀ j, |k j| ≤ 1) →
      |k i| * ‖F k‖ ≤ A * ∑ j ∈ Finset.univ.erase i, |k j|) :
    Tendsto F (𝓝[≠] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, h₀, h⟩ := exists_radius hF hr hK hb hA hd (half_pos hε)
  have hc : Continuous size := by
    unfold size
    fun_prop
  have hz : size 0 < r := by simpa [size] using h₀
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hc.continuousAt.eventually (gt_mem_nhds hz))] with k hk hs
  rw [dist_zero_right]
  exact (h k hk hs.le).trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish
end
