module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Hollow

/-! Choose one site for countably many averaged statements at once. A weighted sum of the errors in units of its own average, together with a weighted sum of the bounded quantities, stays below a constant at some site of positive weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open Filter
open scoped ENNReal Topology
variable {ι K : Type} [Countable K] {l : Filter ι} {X : ι → Type} [∀ i, Fintype (X i)]

omit [Countable K] in
private theorem weighted_tendsto {ε : K → ℝ≥0∞} (hε : ∑' k, ε k ≤ 1) {f : K → ι → ℝ≥0∞}
    (hf : ∀ k i, f k i ≤ 1) (h : ∀ k, Tendsto (f k) l (𝓝 0)) :
    Tendsto (fun i => ∑' k, ε k * f k i) l (𝓝 0) := by
  have ht (k : K) : ε k ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum _ k).trans hε)
  have hs : Summable fun k => (ε k).toReal :=
    ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hε)
  have hle (k : K) (i : ι) : ε k * f k i ≤ ε k := mul_le_of_le_one_right' (hf k i)
  have hr : Tendsto (fun i => ∑' k, (ε k * f k i).toReal) l (𝓝 (∑' _ : K, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun k => ?_) (.of_forall fun i k => ?_)
    · have hz := ENNReal.Tendsto.const_mul (h k) (.inr (ht k))
      rw [mul_zero] at hz
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
    · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (ht k) (hle k i)
  rw [tsum_zero] at hr
  have := ENNReal.tendsto_ofReal hr
  rw [ENNReal.ofReal_zero] at this
  refine this.congr fun i => ?_
  rw [← ENNReal.tsum_toReal_eq fun k => ne_top_of_le_ne_top (ht k) (hle k i),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((tsum_le_tsum fun k => hle k i).trans hε))]

private theorem select {Y : Type} [Fintype Y] {π f h : Y → ℝ≥0∞} (hπ : ∑ x, π x = 1)
    (hf : ∑ x, π x * f x ≤ 1) (hh : ∑ x, π x * h x ≤ 1) :
    ∃ x, π x ≠ 0 ∧ f x ≤ 3 ∧ h x ≤ 3 := by
  by_contra! hn
  have h₁ (x : Y) : π x * 3 ≤ π x * (f x + h x) := by
    by_cases hx : π x = 0
    · simp [hx]
    refine mul_le_mul_right ?_ _
    by_cases hy : f x ≤ 3
    · exact (hn x hx hy).le.trans (le_add_left le_rfl)
    · exact (not_le.mp hy).le.trans (le_add_right le_rfl)
  have h₂ := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h₁ x
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at h₂
  rw [hπ,one_mul] at h₂
  have h₃ := h₂.trans (add_le_add hf hh)
  rw [one_add_one_eq_two] at h₃
  exact absurd h₃ (by norm_num)

/-- A single choice of sites serves countably many vanishing and bounded averages. -/
theorem choose_sites (π : ∀ i, X i → ℝ≥0∞) (hπ : ∀ i, ∑ x, π i x = 1)
    (E B : K → ∀ i, X i → ℝ≥0∞)
    (hE : ∀ k, Tendsto (fun i => ∑ x, π i x * E k i x) l (𝓝 0))
    (hB : ∀ k, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ i in l, ∑ x, π i x * B k i x ≤ C) :
    ∃ x : ∀ i, X i, (∀ i, π i (x i) ≠ 0) ∧
      (∀ k, Tendsto (fun i => E k i (x i)) l (𝓝 0)) ∧
      ∀ k, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ i in l, B k i (x i) ≤ C := by
  obtain ⟨ε,hp,hs⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero K
  have ht (k : K) : ε k ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum _ k).trans hs.le)
  let S (i : ι) (x : X i) := ∑' k, ε k * min 1 (E k i x)
  let s (i : ι) := ∑ x, π i x * S i x
  let b (k : K) (i : ι) := ∑ x, π i x * B k i x
  let M (i : ι) (x : X i) := ∑' k, ε k * (B k i x / (1 + b k i))
  have havg (f : K → ∀ i, X i → ℝ≥0∞) (i : ι) :
      ∑ x, π i x * ∑' k, ε k * f k i x = ∑' k, ε k * ∑ x, π i x * f k i x := by
    simp only [← ENNReal.tsum_mul_left,Finset.mul_sum,mul_left_comm]
    exact (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
  have hs₀ : Tendsto s l (𝓝 0) := by
    simp only [s,S,fun i => havg (fun k i x => min 1 (E k i x)) i]
    refine weighted_tendsto hs.le (fun k i => ?_) fun k => ?_
    · exact (Finset.sum_le_sum fun x _ => mul_le_of_le_one_right' (min_le_left ..)).trans_eq (hπ i)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hE k)
        (fun _ => zero_le) fun i => Finset.sum_le_sum fun x _ => mul_le_mul_right (min_le_right ..) _
  have hM (i : ι) : ∑ x, π i x * M i x ≤ 1 := by
    rw [havg (fun k i x => B k i x / (1 + b k i)) i]
    refine (tsum_le_tsum fun k => mul_le_of_le_one_right' ?_).trans hs.le
    simp only [div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_left le_rfl)
  have hS (i : ι) : ∑ x, π i x * (S i x / s i) ≤ 1 := by
    simp only [div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact ENNReal.div_self_le_one
  choose x hx h₁ h₂ using fun i => select (hπ i) (hS i) (hM i)
  refine ⟨x,hx,fun k => ?_,fun k => ?_⟩
  · have hle (i : ι) : min 1 (E k i (x i)) ≤ (ε k)⁻¹ * (3 * s i) := by
      have h₃ : S i (x i) ≤ 3 * s i :=
        (ENNReal.div_le_iff_le_mul (.inr (by norm_num)) (.inr (by norm_num))).mp (h₁ i)
      exact (ENNReal.mul_le_iff_le_inv (hp k).ne' (ht k)).mp ((le_tsum _ k).trans h₃)
    have hz : Tendsto (fun i => (ε k)⁻¹ * (3 * s i)) l (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := (ε k)⁻¹)
        (ENNReal.Tendsto.const_mul (a := 3) hs₀ (.inr (by norm_num)))
        (.inr (ENNReal.inv_ne_top.mpr (hp k).ne'))
      simpa using this
    have hm := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => zero_le) hle
    refine hm.congr' ?_
    filter_upwards [hm.eventually_lt_const (show (0:ℝ≥0∞) < 1 from one_pos)] with i hi
    exact min_eq_right (((min_lt_iff.mp hi).resolve_left (lt_irrefl _)).le)
  · obtain ⟨C,hC,hc⟩ := hB k
    refine ⟨(ε k)⁻¹ * (3 * (1+C)),ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hp k).ne')
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hC⟩)),
      hc.mono fun i hi => ?_⟩
    have h₃ : ε k * (B k i (x i) / (1 + b k i)) ≤ 3 := (le_tsum _ k).trans (h₂ i)
    have hb : 1 + b k i ≠ ∞ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top,ne_top_of_le_ne_top hC hi⟩
    refine (ENNReal.mul_le_iff_le_inv (hp k).ne' (ht k)).mp ?_
    rw [← mul_div_assoc,ENNReal.div_le_iff_le_mul (.inl (by simp)) (.inl hb)] at h₃
    exact h₃.trans (mul_le_mul_right (add_le_add_right hi 1) 3)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
