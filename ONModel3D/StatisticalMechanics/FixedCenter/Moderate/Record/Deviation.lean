module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Tail

/-! The bound of the tail of the predicted magnetization of a lattice spin, summed over the
coins. The block scale is of the order `log (2 / p) / r²`. See
research/critical-state/work/moderate.md, section 三, item 6. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Filter
open Domination (block cell)
variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b) {β s h p : ℝ} {k : ℕ}

theorem bottom_pos : 0 < bottom := Real.exp_pos _

theorem difference_slide (F : Spin N → ℝ) (R : ℕ) (y : DyadicTorus k)
    (ω : DyadicTorus k → Spin N) :
    local_difference F R 0 (slide y ω) = local_difference F R y ω := by
  simp only [local_difference, block, slide, zero_add, add_comm y]

/-- The mean square of the predicted difference between a site and its block. -/
theorem sum_coin_difference_le (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1) (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) (hhp : h ≤ p) (hsp : s ≤ p) {C D e l : ℝ} (hC : 0 < C) (hD : 0 ≤ D)
    (hν : Regular (lattice β a b k s h) (readings hab) C (ripple N k h))
    (hu : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (f : ι → Outcome a b → (DyadicTorus k → Spin N) → ℝ) (u : ℝ), Kernel (outcomeLaw a b p) f →
        (∀ i x ω, bottom ≤ f i x ω) → Sparse (lattice β a b k s h) (outcomeLaw a b p) (readings hab)
          f toll ((h + s) ^ 2) u → 0 < u → u ≤ 1 → (h + s) ^ 2 ≤ 2 * u → ∀ F ∈ readings hab,
            ∑ x, gap (lattice β a b k s h) (outcomeLaw a b p) f Finset.univ (fun ω => F (ω x))
              (∫ ω, F (ω x) ∂lattice β a b k s h) ≤
                Fintype.card (DyadicTorus k) * (D * (u ^ e + ripple N k h)))
    {F : Spin N → ℝ} (hF : F ∈ readings hab) {Q : ℕ} (hQ : 0 < Q) (hl : l = (8 * (Q : ℝ))⁻¹)
    {R : (DyadicTorus k → Bool) → _ → Finset (Vertex (DyadicTorus k))}
    (hR : Moderate.Reads a b R) (x : DyadicTorus k) :
    ∑ ω, coin p ω * mean (dyadicAction β a b k s h) (fun σ => look hab (dyadicAction β a b k s h)
      (fun σ => local_difference F Q x (lower σ)) (R ω σ) σ ^ 2) ≤
        256 * (C + 4) * bottom⁻¹ * toll * ((Q : ℝ) ^ 2 * (p * (D * ((p + l ^ 2) ^ e +
          ripple N k h) + (h + s) ^ 2))) := by
  have hp1 : p ≤ 1 := by linarith
  have := outcome_probability (a := a) (b := b) hp.le hp1
  have hf := kernel_reading (T := DyadicTorus k) hab hs hs1 hh.le hh1 hp.le hp1
  have hr := ripple_nonneg (N := N) (k := k) hh.le
  have hc := continuous_reading hab hF
  have hfs := fair_sign (a := a) (b := b) hp.le hp1
  have hlow := bottom_le_reading (T := DyadicTorus k) hab hs hs1 hh.le hh1
  have hsr := sparse_reading (k := k) (ν := lattice β a b k s h) hab hs hs1 hh.le hh1 hp.le hp1
  have hQ1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ
  have hl0 : 0 < l := by rw [hl]; positivity
  have hl1 : l ≤ 8⁻¹ := by
    rw [hl]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hl2 : l ^ 2 ≤ 1 / 64 := (pow_le_pow_left₀ hl0.le hl1 2).trans_eq (by norm_num)
  have hlF (t : Spin N) : |l * F t| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hl0]
    have h1 := mul_le_mul hl1 (hν.bound F hF t) (abs_nonneg _) (by norm_num)
    linarith
  have hδ : (h + s) ^ 2 ≤ 2 * (p + l ^ 2) := by
    have h1 := pow_le_pow_left₀ (add_nonneg hh.le hs) (add_le_add hhp hsp) 2
    nlinarith [sq_nonneg l]
  have hg := kernel_probe (T := DyadicTorus k) hfs hc hlF
  have h1 := high_le (K := toll) (δ := (h + s) ^ 2) (u := p)
    (m := D * ((p + l ^ 2) ^ e + ripple N k h)) (R := Q) hν hC hfs hf bottom_pos bottom_le
      hlow hsr hF hQ hl (by positivity) (hu (DyadicTorus k ⊕ DyadicTorus k)
        (Sum.elim (reading hab s h) (probe sign l F)) (p + l ^ 2) (hf.sum hg)
        (fun i x ω => by
          cases i
          exacts [hlow _ x ω, bottom_le.trans (probe_ge hfs hlF _ x ω)])
        (hsr.sum (sparse_probe hfs hc hF l one_le_toll (sq_nonneg _))) (by positivity)
          (by linarith) hδ)
  have hG := continuous_difference (k := k) hc Q 0
  have h2 := card_mul_gap (β := β) (k := k) hab hs hs1 hh.le hh1 hp.le hp1 hG 0 x
  simp only [difference_slide] at h2
  change _ * gap _ _ _ _ (local_difference F Q x) 0 =
    ∑ y, gap _ _ _ _ (local_difference F Q y) 0 at h2
  rw [← h2] at h1
  have hV : (0 : ℝ) < Fintype.card (DyadicTorus k) := Nat.cast_pos.mpr Fintype.card_pos
  have hGx := continuous_difference (k := k) hc Q x
  refine (sum_coin_observed_le (β := β) (s := s) (h := h) (φ := fun t => t ^ 2) hab
    even_two.convexOn_pow (continuous_pow 2) hp.le hp1 hGx hR).trans ?_
  rw [sum_coin_sq hab hs hs1 hh.le hh1 hp.le hp1 hGx]
  refine le_of_mul_le_mul_left (h1.trans_eq ?_) hV
  ring

/-- The predicted magnetization of a lattice spin has a small tail. -/
theorem tail_le (hβ : 0 < β) : TailBound hab β := by
  intro e he0 he
  obtain ⟨C, hC, hreg⟩ := exists_regular hab hβ
  obtain ⟨D, hD, hD'⟩ := exists_uniform (N := N) (A := Outcome a b) hC bottom_pos
    bottom_le one_le_toll he
  set L := 256 * (C + 4) * bottom⁻¹ * toll with hL
  have hL0 : 0 ≤ L := by
    have h1 := bottom_pos
    have h2 := one_le_toll
    positivity
  set B := 7744 * C + 1 with hB
  have hB1 : 1 ≤ B := by linarith
  refine ⟨4 * L * D * ((4 * B ^ 2 + 1) * (4 * B ^ 2)) + 32 * L * B ^ 2 + 1, by positivity,
    fun h₀ ε h0 hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * (B * Real.log (2 / h₀) / h₀ ^ 2))
  filter_upwards [eventually_ripple N h0 hε (B := (16 * L * D * B ^ 2 + 16) / h₀ ^ 2),
    eventually_ge_atTop n] with k hk hkn h hh s hs p hp hp2 hhp hsp r hr hpr R hR x
  have hh0 : 0 < h := h0.trans_le hh.1
  have hp1 : p ≤ 1 := by linarith
  have hr0 : 0 < r := h0.trans_le hr.1
  have hy := one_le_log hp hp2
  have hν := hreg k s h hs.1 hs.2 hh0 hh.2
  have hq := ripple_nonneg (N := N) (k := k) hh0.le
  have := outcome_probability (a := a) (b := b) hp.le hp1
  obtain ⟨i, hi1, hi2⟩ := exists_dyadic hB1 hy hr0 hr.2
  have hik : i ≤ k + 2 := by
    by_contra hcon
    have e1 : Real.log (2 / p) ≤ Real.log (2 / h₀) := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left two_pos.le h0 (hh.1.trans hhp))
    have e2 : B * Real.log (2 / p) / r ^ 2 ≤ B * Real.log (2 / h₀) / h₀ ^ 2 := by
      have e3 := pow_le_pow_left₀ h0.le hr.1 2
      have e4 := mul_le_mul_of_nonneg_left e1 (zero_le_one.trans hB1)
      exact div_le_div₀ ((mul_nonneg (zero_le_one.trans hB1) (zero_le_one.trans hy)).trans e4) e4
        (by positivity) e3
    have e5 : (n : ℝ) ≤ k := by exact_mod_cast hkn
    have e6 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have e7 : (2:ℝ) ^ k ≤ 2 ^ i := pow_le_pow_right₀ one_le_two (by omega)
    linarith
  set P : ℝ := (2:ℝ) ^ i with hP
  have hP1 : 1 ≤ P := one_le_pow₀ one_le_two
  have hP0 : 0 < P := one_pos.trans_le hP1
  have hcast : ((2 ^ i : ℕ) : ℝ) = P := by push_cast; rfl
  have hF := coordinate_mem hab a
  have hmean : mean (dyadicAction β a b k s h) (coordinate (.inl x) a) =
      ∫ ω, (ω x).val a ∂lattice β a b k s h :=
    (integral_lattice (continuous_site (Anisotropy.continuous_value a) x)).symm
  have h1 (ω : DyadicTorus k → Bool) := tail_split (z := r * P / (968 * C)) hab
    hC hν hF (hR ω).1 (hR ω).2.1 hik x hr0 (by positivity)
  have h2 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (h1 ω) (coin_nonneg hp.le hp1 ω)
  rw [hmean]
  refine h2.trans ?_
  have h3 := sum_coin_difference_le (β := β) (Q := 2 ^ i) (e := e) (l := (8 * P)⁻¹) hab hs.1 hs.2
    hh0 hh.2 hp hp2 hhp hsp hC hD hν (fun ι _ _ f u hf hlo hsf hu hu1 hδ =>
      hD' k (lattice β a b k s h) (readings hab) (outcomeLaw a b p) sign (ripple N k h)
        ((h + s) ^ 2) hq (sq_nonneg _) hν (fair_sign hp.le hp1) ι f u hf hlo hsf hu hu1 hδ)
          hF (by positivity) (by rw [hcast]) hR x
  rw [hcast, ← hL] at h3
  have h4 := scale_exp_le (B := B) (P := P) hC hp hr0 hP0 (by linarith)
    (zero_le_one.trans hy) hi1
  have hδ : (h + s) ^ 2 ≤ 2 * p := by
    have e1 := pow_le_pow_left₀ (add_nonneg hh0.le hs.1) (add_le_add hhp hsp) 2
    nlinarith
  have h5 := scale_total_le (q := ripple N k h) he0.le he hp hr0 hr.2 hB1 hy hpr hP1 hi2 rfl hL0 hD
    hq hδ
  have h6 : (16 * L * D * B ^ 2 + 16) / r ^ 2 * ripple N k h ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hq) (hk h hh.1)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ h0.le hr.1 2)
  have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 / r ^ 2)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_coin, one_mul]
  simp only [mul_left_comm (coin p _), ← Finset.mul_sum]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
