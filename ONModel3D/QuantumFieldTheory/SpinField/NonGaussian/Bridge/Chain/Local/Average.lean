module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Return

/-! Averages over sparse lists of shells. The form of two different leg windows passes to the iterated limit, where the diagonal disappears. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Finset
open Speed (sparse pair_sum le_square)
open scoped ENNReal Topology

/-- A quadratic form in the marks passes to the limit of sparse averages. -/
theorem form_limit {α β γ σ m₀ n₀ : ℝ} {m n : ℕ → ℝ} {s : ℕ → ℕ → ℝ} {V : Ultrafilter ℕ} (hγ : 0 ≤ γ)
    (hs : ∀ k l, 0 ≤ s k l) (hc : ∀ k l, s k l = s l k) (hV : (V:Filter ℕ) ≤ atTop)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in V, ∀ᶠ k in V, |s k l-σ| ≤ ε)
    (hm : Tendsto m V (𝓝 m₀)) (hn : Tendsto n V (𝓝 n₀))
    (form : ∀ (T : Finset ℕ) (t : ℕ → ℝ), (∀ k, 0 ≤ t k) → α*(∑ k ∈ T, t k*m k)^2 -
      2*β*(∑ k ∈ T, t k*m k)*(∑ k ∈ T, t k*n k) + γ*∑ k ∈ T, ∑ l ∈ T, t k*t l*s k l ≤ 0) :
    α*m₀^2 - 2*β*m₀*n₀ + γ*σ ≤ 0 := by
  have key (M : ℕ) : ∃ x y : ℝ, |x-m₀| ≤ 1/((M:ℝ)+1) ∧ |y-n₀| ≤ 1/((M:ℝ)+1) ∧
      α*x^2 - 2*β*x*y + γ*((1-1/((M:ℝ)+1))*(σ-1/((M:ℝ)+1))) ≤ 0 := by
    set ε := 1/((M:ℝ)+1) with hε'
    have hε : 0 < ε := by positivity
    have h₁ : ∀ᶠ l in V, |m l-m₀| ≤ ε := (Metric.tendsto_nhds.mp hm ε hε).mono fun _ h => h.le
    have h₂ : ∀ᶠ l in V, |n l-n₀| ≤ ε := (Metric.tendsto_nhds.mp hn ε hε).mono fun _ h => h.le
    obtain ⟨f,hf,hg⟩ := sparse (P := fun l => |m l-m₀| ≤ ε ∧ |n l-n₀| ≤ ε)
      (Q := fun l k => l < k ∧ |s k l-σ| ≤ ε) (h₁.and h₂) (by
        filter_upwards [hl ε hε] with l h
        filter_upwards [h,hV (eventually_gt_atTop l)] with k k₁ k₂
        exact ⟨k₂,k₁⟩)
    have hi : Function.Injective f := (strictMono_nat_of_lt_succ fun i =>
      (hg i (i+1) (Nat.lt_succ_self i)).1).injective
    have hN : (0:ℝ) < ((M+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
    let S := (range (M+1)).image f
    have hmean (g : ℕ → ℝ) (b : ℝ) (hb : ∀ i, |g (f i)-b| ≤ ε) : |∑ k ∈ S, (1/(M+1:ℕ):ℝ)*g k - b| ≤ ε := by
      have hb' : b = ∑ i ∈ range (M+1), (1/(M+1:ℕ):ℝ)*b := by
        rw [sum_const,card_range,nsmul_eq_mul]; field_simp
      rw [pair_sum hi,hb',← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans_eq
        (show ∑ _i ∈ range (M+1), (1/(M+1:ℕ):ℝ)*ε = ε by
          rw [sum_const,card_range,nsmul_eq_mul]; field_simp))
      rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 1/(M+1:ℕ))]
      exact mul_le_mul_of_nonneg_left (hb i) (by positivity)
    refine ⟨_,_,hmean m m₀ fun i => (hf i).1,hmean n n₀ fun i => (hf i).2,?_⟩
    have hq := form S (fun _ => 1/(M+1:ℕ)) fun _ => by positivity
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hγ) _) hq
    have hd : ∑ k ∈ S, ∑ l ∈ S, (1/(M+1:ℕ):ℝ)*(1/(M+1:ℕ))*s k l =
        (1/(M+1:ℕ):ℝ)^2*∑ i ∈ range (M+1), ∑ j ∈ range (M+1), s (f i) (f j) := by
      unfold S
      rw [pair_sum hi,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [pair_sum hi,mul_sum]
      exact sum_congr rfl fun j _ => by rw [sq]
    have hh := le_square (G := fun i j => s (f i) (f j)) (K := σ-ε) (M+1) (fun i => hs _ _) fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · rw [hc]; linarith only [(abs_le.mp (hg i j h).2).1]
      · linarith only [(abs_le.mp (hg j i h).2).1]
    rw [hd]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    rw [hε']
    push_cast
    field_simp
  choose x y hx hy hh using key
  have hz : Tendsto (fun M : ℕ => 1/((M:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx' : Tendsto x atTop (𝓝 m₀) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hx hz)
  have hy' : Tendsto y atTop (𝓝 n₀) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hy hz)
  have := le_of_tendsto_of_tendsto' ((((hx'.pow 2).const_mul α).sub (((hx'.const_mul (2*β)).mul hy'))).add
    (((hz.const_sub 1).mul (hz.const_sub σ)).const_mul γ)) tendsto_const_nhds hh
  rwa [sub_zero,sub_zero,one_mul] at this

variable {t : ℝ} {ψ : ℕ → Point 2 → ℝ} {f : Point 2 → ℝ} {H : Point 2 → Point 2 → ℝ}

theorem mass_real (T : Finset ℕ) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hψ : ∀ k, Mark t 0 (ψ k))
    (hf : Measurable f) (h : ∀ k, mass (ψ k) f ≠ ⊤) :
    (mass (∑ k ∈ T, u k • ψ k) f).toReal = ∑ k ∈ T, u k*(mass (ψ k) f).toReal := by
  rw [mass_sum T hu (fun k => (hψ k).nonneg) (fun k => (hψ k).continuous) hf,ENNReal.toReal_sum
    fun k _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h k)]
  exact Finset.sum_congr rfl fun k _ => by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hu k)]

theorem double_real (T : Finset ℕ) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hψ : ∀ k, Mark t 0 (ψ k))
    (hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2) (h : ∀ k l, double (ψ k) (ψ l) H ≠ ⊤) :
    double (∑ k ∈ T, u k • ψ k) (∑ k ∈ T, u k • ψ k) H ≠ ⊤ ∧
    (double (∑ k ∈ T, u k • ψ k) (∑ k ∈ T, u k • ψ k) H).toReal =
      ∑ k ∈ T, ∑ l ∈ T, u k*u l*(double (ψ k) (ψ l) H).toReal := by
  rw [double_sum T hu (fun k => (hψ k).nonneg) (fun k => (hψ k).continuous) hH]
  have hh (k l) : ENNReal.ofReal (u k*u l)*double (ψ k) (ψ l) H ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h k l)
  refine ⟨ENNReal.sum_ne_top.mpr fun k _ => ENNReal.sum_ne_top.mpr fun l _ => hh k l,?_⟩
  rw [ENNReal.toReal_sum fun k _ => ENNReal.sum_ne_top.mpr fun l _ => hh k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.toReal_sum fun l _ => hh k l]
  exact Finset.sum_congr rfl fun l _ => by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg (hu k) (hu l))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
