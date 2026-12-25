module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Apart

/-! The two Laplacians of different pairs at the origin and off the origin do not interact:
the cells of the two windows off the origin only interact when they are adjacent, and
the gain of the distant prediction makes their total small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open InnerProductSpace Metric Finset Filter
open scoped ContDiff Laplacian Topology

variable {S : Form} {p q u k : Space → ℝ}

/-- One cell of the third window interacts with the adjacent part of the fourth. -/
theorem outer_cell (hS : Positive S) (hl : Lone S) (hn : Near S) (sp : Smooth p) (sq : Smooth q)
    (su : Smooth u) (sk : Smooth k) (bp : ∀ x, p x ≠ 0 → ‖x‖ ≤ 1/8)
    (bq : ∀ x, q x ≠ 0 → ‖x‖ ≤ 1/8) (bu : ∀ x, u x ≠ 0 → 1 ≤ ‖x‖)
    (bk : ∀ x, k x ≠ 0 → 1 ≤ ‖x‖) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (m : ℕ) (a : Space), 4 ≤ m →
      |S (Δ p) (Δ q) (Δ fun x => u x * cell ((1/2)^m/8) a x) k| ≤
        D * (1/8)^m * Real.sqrt ((1/2)^m) := by
  obtain ⟨A,hA⟩ := su.compact.isCompact.isBounded.exists_norm_le
  obtain ⟨C,hC⟩ := hn p (Δ q) sp sq.laplacian.window bp
    (fun x hx => near_support bq (by_contra fun h => hx (laplacian_support h))) A
  obtain ⟨L,pL,hL⟩ := laplace_cell su
  obtain ⟨U,pU,hU⟩ := su.exists_bound
  obtain ⟨V,pV,hV⟩ := unit_smooth.exists_bound
  obtain ⟨K,pK,hK⟩ := sk.exists_bound
  set N := U*V + 64*L + 1 with hN
  have pN : 0 < N := by positivity
  have pK' : 0 < K + 1 := by positivity
  refine ⟨N * (K+1) * |C|,by positivity,fun m a hm => ?_⟩
  set s : ℝ := (1/2)^m/8 with hsd
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    have : ((1:ℝ)/2)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hsi : (s⁻¹)^2 = 64 * 4^m := by
    rw [hsd,inv_div,div_pow,← pow_mul,mul_comm m 2,pow_mul,one_div,inv_pow,inv_pow]
    norm_num
  have su' : Smooth fun x => u x * cell s a x := smooth_mul (cell_smooth s a) su
  by_cases h0 : ∃ x, u x * cell s a x ≠ 0
  swap
  · push Not at h0
    rw [show (fun x => u x * cell s a x) = 0 from funext h0,
      show Δ (0 : Space → ℝ) = 0 from funext fun x => laplacian_support (by simp)]
    simp only [map_zero,LinearMap.zero_apply,abs_zero]
    positivity
  obtain ⟨y,hy⟩ := h0
  have hyc := cell_support hs (right_ne_zero_of_mul hy)
  have hyu := left_ne_zero_of_mul hy
  let χ : ContDiffBump (s • a) := ⟨3*s,4*s,by positivity,by linarith⟩
  have sχ : Smooth fun x => k x * χ x := smooth_mul χ.contDiff sk
  have sχ' : Smooth fun x => k x * (1 - χ x) := smooth_mul (contDiff_const.sub χ.contDiff) sk
  have he : k = (fun x => k x * χ x) + fun x => k x * (1 - χ x) := by
    funext x; simp only [Pi.add_apply]; ring
  have hz : S (Δ p) (Δ q) (Δ fun x => u x * cell s a x) (fun x => k x * (1 - χ x)) = 0 := by
    refine outer_apart hS hl sp sq su' sχ' bp bq (fun x hx => bu x (left_ne_zero_of_mul hx))
      (fun x hx => bk x (left_ne_zero_of_mul hx)) (Set.disjoint_left.mpr fun x h1 h2 => ?_)
    have h3 := mem_closedBall.mp (cell_tsupport hs a (tsupport_mul_subset_right h1))
    have h4 : x ∈ {x : Space | 3*s ≤ dist x (s • a)} :=
      closure_minimal (s := Function.support fun x => k x * (1 - χ x)) (fun w hw => by
        by_contra h
        refine right_ne_zero_of_mul (show k w * (1 - χ w) ≠ 0 from hw) ?_
        rw [χ.one_of_mem_closedBall (x := w) (mem_closedBall.mpr (not_le.mp h).le),sub_self])
        (isClosed_le continuous_const (by fun_prop)) h2
    have h4 : 3*s ≤ dist x (s • a) := h4
    linarith
  have hb := hC m y hm (bu y hyu) (hA y (subset_tsupport u hyu))
    (N⁻¹ • fun x => u x * cell s a x) ((K+1)⁻¹ • fun x => k x * χ x)
    ⟨su'.smooth.const_smul N⁻¹,su'.compact.smul_left⟩ (fun x => ?_) (fun x => ?_) (fun x hx => ?_)
    (sχ.window.smul _) (fun x => ?_) fun x hx => ?_
  · have hsm : Δ (N⁻¹ • fun x => u x * cell s a x) = N⁻¹ • Δ fun x => u x * cell s a x :=
      funext fun x => laplacian_smul N⁻¹ (su'.smooth.contDiffAt.of_le (by simp))
    rw [hsm] at hb
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hb
    rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr pN),abs_of_pos (inv_pos.mpr pK'),
      inv_mul_le_iff₀ pK',inv_mul_le_iff₀ pN] at hb
    have h1 : S (Δ p) (Δ q) (Δ fun x => u x * cell s a x) k =
        S (Δ p) (Δ q) (Δ fun x => u x * cell s a x) (fun x => k x * χ x) := by
      conv_lhs => rw [he]
      rw [map_add,hz,add_zero]
    rw [h1]
    refine hb.trans ?_
    have h2 : C * (1/8)^m * Real.sqrt ((1/2)^m) ≤ |C| * (1/8)^m * Real.sqrt ((1/2)^m) := by
      gcongr; exact le_abs_self C
    calc _ ≤ N * ((K+1) * (|C| * (1/8)^m * Real.sqrt ((1/2)^m))) := by gcongr
      _ = _ := by ring
  · change |N⁻¹ * (u x * cell s a x)| ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr pN),inv_mul_le_iff₀ pN,mul_one,abs_mul]
    have := mul_le_mul (hU x) (hV (s⁻¹ • x - a)) (abs_nonneg _) pU
    change |u x| * |cell s a x| ≤ _ at this
    linarith
  · rw [laplacian_smul N⁻¹ (su'.smooth.contDiffAt.of_le (by simp)),smul_eq_mul,abs_mul,
      abs_of_pos (inv_pos.mpr pN),inv_mul_le_iff₀ pN]
    refine (hL s hs hs1 a x).trans ?_
    rw [hsi]
    have : (0:ℝ) < 4^m := by positivity
    nlinarith [mul_nonneg pU pV]
  · have h1 := cell_support hs (right_ne_zero_of_mul (right_ne_zero_of_mul (show
      N⁻¹ * (u x * cell s a x) ≠ 0 from hx)))
    have h2 := norm_sub_le_norm_sub_add_norm_sub x (s • a) y
    rw [norm_sub_rev (s • a) y] at h2
    linarith
  · change |(K+1)⁻¹ * (k x * χ x)| ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr pK'),inv_mul_le_iff₀ pK',mul_one,abs_mul,
      abs_of_nonneg χ.nonneg]
    have := mul_le_mul (hK x) (χ.le_one (x := x)) χ.nonneg pK
    linarith
  · have h1 : x ∈ Function.support χ := right_ne_zero_of_mul (right_ne_zero_of_mul (show
      (K+1)⁻¹ * (k x * χ x) ≠ 0 from hx))
    rw [χ.support_eq,mem_ball_iff_norm] at h1
    have h1 : ‖x - s • a‖ < 4*s := h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub x (s • a) y
    rw [norm_sub_rev (s • a) y] at h2
    linarith

theorem outer_of_positive (hS : Positive S) (hl : Lone S) (hn : Near S) : Outer S := by
  intro p q u k sp sq su sk bp bq bu bk
  obtain ⟨D,pD,hD⟩ := outer_cell hS hl hn sp sq su sk bp bq bu bk
  obtain ⟨A,pA,hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, u x ≠ 0 → ‖x‖ ≤ A := by
    obtain ⟨A,hA⟩ := su.compact.isCompact.isBounded.exists_norm_le
    exact ⟨max A 0,le_max_right _ _,fun x hx => (hA x (subset_tsupport u hx)).trans
      (le_max_left _ _)⟩
  have hb (m : ℕ) (hm : 4 ≤ m) : |S (Δ p) (Δ q) (Δ u) k| ≤
      (16*(A+2))^3 * D * Real.sqrt ((1/2)^m) := by
    set s : ℝ := (1/2)^m/8 with hsd
    have hs : 0 < s := by positivity
    have hs1 : s ≤ 1 := by
      have : ((1:ℝ)/2)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    set n := ⌈(A + s)/s⌉₊
    have hn1 : (A + s)/s ≤ n := Nat.le_ceil _
    have hn2 : (n:ℝ) < (A + s)/s + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsm : s * 2^m = 1/8 := by
      rw [hsd,div_mul_eq_mul_div,← mul_pow]; norm_num
    have hn3 : 2*(n:ℝ) ≤ 16*(A+2) * 2^m := by
      have h1 : (A + s)/s + 1 = (A + 2*s)/s := by field_simp; ring
      rw [h1,lt_div_iff₀ hs] at hn2
      have h2 : (n:ℝ) * s * 2^m ≤ (A+2) * 2^m := by
        have : (n:ℝ) * s ≤ A + 2 := by linarith
        gcongr
      rw [mul_assoc,hsm] at h2
      linarith
    rw [div_le_iff₀ hs,mul_comm] at hn1
    have he : S (Δ p) (Δ q) (Δ u) k =
        ∑ α ∈ cube n, S (Δ p) (Δ q) (Δ fun x => u x * cell s (label n α) x) k := by
      conv_lhs => rw [split hs hA hn1]
      rw [laplace_sum _ fun α _ => (smooth_mul (cell_smooth s _) su).smooth]
      simp only [map_sum,LinearMap.sum_apply]
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun α _ => hD m _ hm).trans ?_)
    rw [sum_const,nsmul_eq_mul,cube_card]
    push_cast
    calc (2*(n:ℝ))^3 * (D * (1/8)^m * Real.sqrt ((1/2)^m))
        ≤ (16*(A+2) * 2^m)^3 * (D * (1/8)^m * Real.sqrt ((1/2)^m)) := by gcongr
      _ = (16*(A+2))^3 * D * Real.sqrt ((1/2)^m) * ((2^m)^3 * (1/8)^m) := by ring
      _ = _ := by
        rw [← pow_mul,mul_comm m 3,pow_mul,← mul_pow]
        norm_num
  have ht : Tendsto (fun m : ℕ => (16*(A+2))^3 * D * Real.sqrt ((1/2)^m)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
    simpa using h1.const_mul ((16*(A+2))^3 * D)
  exact abs_nonpos_iff.mp (ge_of_tendsto ht (eventually_atTop.mpr ⟨4,hb⟩))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
