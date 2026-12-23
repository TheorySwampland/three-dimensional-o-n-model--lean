module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Speed.Iterate
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Evaluate the form and the time on long averages of sparse shells. The mean near a mark equals the mean near an endpoint times the mark, and the double reading is its square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Speed

open Filter Finset
open scoped Topology

variable {J C σ c₀ n₀ : ℝ} {c n : ℕ → ℝ} {s r : ℕ → ℕ → ℝ} {V : Ultrafilter ℕ}

theorem Shells.diagonal_le (h : Shells J c n s r C) (k : ℕ) : s k k ≤ 2*C^2 := by
  have hf := h.form {k} 1 fun _ => zero_le_one
  simp only [sum_singleton,Pi.one_apply,one_mul] at hf
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.bounded k
  linarith only [hf,mul_nonneg (sq_nonneg (c k)) h.positive.le,mul_le_mul h₂ h₄ h₃ (h₁.trans h₂)]

/-- The averages over a sparse list of M shells. -/
theorem Shells.average (h : Shells J c n s r C) (hV : (V:Filter ℕ) ≤ atTop)
    (hn : Nested V s r σ) (hc : Tendsto c V (𝓝 c₀)) (hm : Tendsto n V (𝓝 n₀))
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (he : 0 < ε) (hσ : 0 ≤ σ) :
    ∃ x y : ℝ, |x-c₀| ≤ ε ∧ |y-n₀| ≤ ε ∧
      x^2*J - 2*x*y + (1-1/M)*(σ-ε) ≤ 0 ∧
      ∀ a : ℝ, 0 ≤ a^2*J - 4*a*y + 2*((2*C^2+2*C)/M + (2*σ+4*ε)) := by
  have h₁ : ∀ᶠ l in V, |c l-c₀| ≤ ε :=
    (Metric.tendsto_nhds.mp hc ε he).mono fun _ hl => hl.le
  have h₂ : ∀ᶠ l in V, |n l-n₀| ≤ ε :=
    (Metric.tendsto_nhds.mp hm ε he).mono fun _ hl => hl.le
  obtain ⟨f,hf,hg⟩ := sparse (P := fun l => |c l-c₀| ≤ ε ∧ |n l-n₀| ≤ ε)
    (Q := fun l k => l < k ∧ |s k l-σ| ≤ ε ∧ r k l ≤ s k l+ε ∧ r l k ≤ ε) (h₁.and h₂) (by
      filter_upwards [hn.limit ε he,hn.same ε he,hn.back ε he] with l h₁ h₂ h₃
      filter_upwards [h₁,h₂,h₃,hV (eventually_gt_atTop l)] with k k₁ k₂ k₃ k₄
      exact ⟨k₄,k₁,k₂,k₃⟩)
  have hi : Function.Injective f := (strictMono_nat_of_lt_succ fun i => (hg i (i+1) (Nat.lt_succ_self i)).1).injective
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hs {i j : ℕ} (hij : i ≠ j) : |s (f i) (f j)-σ| ≤ ε := by
    rcases lt_or_gt_of_ne hij with hl | hl
    · rw [h.comm]; exact (hg i j hl).2.1
    · exact (hg j i hl).2.1
  have hr {i j : ℕ} (hij : i ≠ j) : r (f i) (f j) + r (f j) (f i) ≤ σ + 3*ε := by
    wlog hl : i < j generalizing i j
    · rw [add_comm]; exact this hij.symm (lt_of_le_of_ne (not_lt.mp hl) hij.symm)
    obtain ⟨_,a₁,a₂,a₃⟩ := hg i j hl
    linarith only [(abs_le.mp a₁).2,a₂,a₃]
  let S := (range M).image f
  let x := ∑ k ∈ S, (1/M:ℝ)*c k
  let y := ∑ k ∈ S, (1/M:ℝ)*n k
  have hmean (g : ℕ → ℝ) (b : ℝ) (hb : ∀ i, |g (f i)-b| ≤ ε) :
      |∑ k ∈ S, (1/M:ℝ)*g k - b| ≤ ε := by
    have hb' : b = ∑ i ∈ range M, (1/M:ℝ)*b := by
      rw [sum_const,card_range,nsmul_eq_mul]; field_simp
    rw [pair_sum hi,hb',← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans_eq
      (show ∑ _i ∈ range M, (1/M:ℝ)*ε = ε by rw [sum_const,card_range,nsmul_eq_mul]; field_simp))
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 1/M)]
    exact mul_le_mul_of_nonneg_left (hb i) (by positivity)
  have hdouble (G : ℕ → ℕ → ℝ) : ∑ k ∈ S, ∑ l ∈ S, (1/M:ℝ)*(1/M)*G k l =
      (1/M:ℝ)^2 * ∑ i ∈ range M, ∑ j ∈ range M, G (f i) (f j) := by
    unfold S
    rw [pair_sum hi,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pair_sum hi,mul_sum]
    exact sum_congr rfl fun j _ => by rw [sq]
  refine ⟨x,y,hmean c c₀ fun i => (hf i).1,hmean n n₀ fun i => (hf i).2,?_,fun a => ?_⟩
  · have hq := h.form S (fun _ => 1/M) fun _ => by positivity
    rw [hdouble] at hq
    have hl := le_square (G := fun i j => s (f i) (f j)) (K := σ-ε) M (fun i => h.both _ _)
      fun i j hij => by linarith only [(abs_le.mp (hs hij)).1]
    have hl' := mul_le_mul_of_nonneg_left hl (sq_nonneg (1/M:ℝ))
    have hz : (1/M:ℝ)^2*((M^2-M)*(σ-ε)) = (1-1/M)*(σ-ε) := by field_simp
    rw [hz] at hl'
    exact (add_le_add_right hl' _).trans hq
  · have hq := h.time S (fun _ => 1/M) (fun _ => by positivity) a
    rw [hdouble] at hq
    have hu := square_le (G := fun i j => s (f i) (f j) + r (f i) (f j) + r (f j) (f i))
      (D := 2*C^2+2*C) (K := 2*σ+4*ε) M (fun i => by
        linarith only [h.diagonal_le (f i),h.diagonal (f i)]) (fun i j hij => by
        linarith only [(abs_le.mp (hs hij)).2,hr hij]) (by positivity)
    have hu' := mul_le_mul_of_nonneg_left hu (sq_nonneg (1/M:ℝ))
    have hz : (1/M:ℝ)^2*(M*(2*C^2+2*C)+M^2*(2*σ+4*ε)) = (2*C^2+2*C)/M+(2*σ+4*ε) := by field_simp
    rw [hz] at hu'
    exact hq.trans (add_le_add_right (mul_le_mul_of_nonneg_left hu' zero_le_two) _)

/-- The time spent near a mark is the time spent near an endpoint. -/
theorem Shells.limits (h : Shells J c n s r C) (hV : (V:Filter ℕ) ≤ atTop)
    (hn : Nested V s r σ) (hc : Tendsto c V (𝓝 c₀)) (hm : Tendsto n V (𝓝 n₀)) (hσ : 0 ≤ σ) :
    n₀ = c₀*J ∧ σ = c₀^2*J := by
  have hh (m : ℕ) := h.average hV hn hc hm (Nat.succ_pos m)
    (show (0:ℝ) < 1/(m+1) by positivity) hσ
  choose x y hx hy hf ht using hh
  have hz : Tendsto (fun m : ℕ => 1/((m:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx' : Tendsto x atTop (𝓝 c₀) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hx hz)
  have hy' : Tendsto y atTop (𝓝 n₀) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hy hz)
  simp only [Nat.cast_succ] at hf ht
  have hf' := le_of_tendsto_of_tendsto' ((((hx'.pow 2).mul_const J).sub
    ((hx'.const_mul 2).mul hy')).add ((hz.const_sub 1).mul (hz.const_sub σ))) tendsto_const_nhds hf
  rw [sub_zero,sub_zero,one_mul] at hf'
  have ht' (a : ℝ) : 0 ≤ a^2*J - 4*a*n₀ + 2*(2*σ) := by
    have hl := (tendsto_const_nhds (x := a^2*J)).sub (hy'.const_mul (4*a)) |>.add
      (((hz.const_mul (2*C^2+2*C)).add ((tendsto_const_nhds (x := 2*σ)).add (hz.const_mul 4))).const_mul 2)
    rw [mul_zero,mul_zero,zero_add,add_zero] at hl
    refine ge_of_tendsto' hl fun m => ?_
    have := ht m a
    rwa [div_eq_mul_one_div (2*C^2+2*C)] at this
  refine meet h.positive hf' ?_
  have hj := ht' (2*n₀/J)
  have hj' : (2*n₀/J)^2*J - 4*(2*n₀/J)*n₀ + 2*(2*σ) = 4*(σ - n₀^2/J) := by
    have := h.positive.ne'
    field_simp
    ring
  rw [hj'] at hj
  have hk := (div_le_iff₀ h.positive).mp (show n₀^2/J ≤ σ by linarith only [hj])
  linarith only [hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Speed
end
