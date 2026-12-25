module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Span
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Keep

/-! The screening of the coarse overlaps at the end of a short segment, module 八 of
research/phase-diagram/work/deficit.md, from non-gaussianity/positive/coarse.md (1) and
positive/prune.md (6). No exceptional records are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report ProbabilityTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem cond_congr_ae {V Ω : Type} [MeasurableSpace Ω] {K l : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
    {μ : Measure Ω} {ξ : Record K} {Φ Ψ : Record K → Ω → ℝ} (h : ∀ ξ, ∀ᵐ ω ∂μ, Φ ξ ω = Ψ ξ ω) :
    P.cond q μ l Φ ξ = P.cond q μ l Ψ ξ := by
  rw [P.cond_eq, P.cond_eq]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ξ' _ => integral_congr_ae ?_)
  filter_upwards [h ξ'] with ω hω
  rw [hω]

/-- The overlaps do not depend on the version of the predictions. -/
theorem pair_version {V Ω I : Type} [MeasurableSpace Ω] [Fintype I] {K l : ℕ} {P : Protocol V K}
    {q : V → Ω → ℝ} {μ : Measure Ω} {ξ : Record K} {F G : I → Ω → ℝ} (h : ∀ a, F a =ᵐ[μ] G a)
    (ζ : Record K → Ω → ℝ) (c : I → ℝ) (r : ℕ) :
    P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => ζ ξ₁ ω₁ * ζ ξ₂ ω₂ *
      |∑ a, (F a ω₁ - c a) * (F a ω₂ - c a)| ^ (2*r)) ξ =
        P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => ζ ξ₁ ω₁ * ζ ξ₂ ω₂ *
          (∑ a, (G a ω₁ - c a) * (G a ω₂ - c a)) ^ (2*r)) ξ := by
  have h1 : ∀ᵐ ω ∂μ, ∀ a, F a ω = G a ω := ae_all_iff.mpr h
  refine cond_congr_ae fun ξ₁ => ?_
  filter_upwards [h1] with ω₁ h2
  refine cond_congr_ae fun ξ₂ => ?_
  filter_upwards [h1] with ω₂ h3
  simp only [h2, h3, (even_two_mul r).pow_abs]

theorem screen_holds (h : Setting β ν i j) : Screen i j ν := by
  intro A γ hA hγ
  have hA0 : 0 < A := by linarith
  set g₁ := min γ 1 with hg₁
  have hg0 : 0 < g₁ := lt_min hγ one_pos
  set ε₀ := 1 / (4000 * A) with hε₀
  have hε0 : 0 < ε₀ := by positivity
  have hεA : A * ε₀ = 1/4000 := by rw [hε₀]; field_simp
  have hε1 : ε₀ ≤ 1/4000 := by nlinarith
  set D := (8 * A + 2) / g₁ with hD
  have hDg : D * g₁ = 8 * A + 2 := div_mul_cancel₀ _ hg0.ne'
  have hD0 : 0 < D := by positivity
  refine ⟨ε₀, hε0, ε₀, hε0, 1/2000, by norm_num, D, fun η hη hη' C₀ c C hc => ?_⟩
  obtain ⟨Cs, hCs, R₀, hsc⟩ := coarse_scaled h hη (by linarith) C₀
  obtain ⟨Ce, hCe, engine⟩ := engine
  have hCs0 : 0 < Cs := by linarith
  have hCe0 : 0 < Ce := by linarith
  set Cc := 4 * (max C 0 + 1) with hCc
  have hCc0 : 0 < Cc := by
    have := le_max_right C 0
    positivity
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp ((late_choice hA Ce Cs Cc hCe0.le).and
    ((late_power 2 (a := -D) (b := 0) (by linarith)).and (Filter.eventually_ge_atTop 1)))
  refine ⟨k₀, R₀, fun R hR hrec k hk s w τ hs hs' hw hw' hτ hτ' K m P step hF I _ B vec layer
    width side hB hco p k₁ k₂ hk₁₂ hmD htime hpast hfront => ?_⟩
  obtain ⟨hch, hD2, hk1⟩ := hk₀ k hk
  obtain ⟨hR1, hscale⟩ := hsc R hR hrec
  have hk1' := hch.one
  have hkpos : (0:ℝ) < k := by linarith
  rw [Real.rpow_zero] at hD2
  have hq := signal_bounded h (slab s w R)
  have hq' := hq.regular ν.toMeasure
  have hS := hscale s w hs' hw' k A ε₀ B I vec layer width side hA hco
  have hcard := (coarse_card hk1 hA hε0.le (by linarith) hco hB).trans hch.card
  set U := coordinate (signal i j (slab s w R)) fun a x => vec a x / √(unit i j ν R) with hU
  have hUc : coarse i j ν R vec = U := coarse_coordinate vec
  have tU (a : I) : Tame (U a) := tame_coordinate hq _ a
  set u := level k with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hk1' (by norm_num)
  set n := ⌈u⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.one_le_ceil_iff.mpr (by linarith)
  have hn2 : u ≤ n := Nat.le_ceil u
  have hn3 : (n:ℝ) ≤ 2 * u := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hu1)]
  set L := (k:ℝ) ^ (8 * A) with hL
  have hL1 : 1 ≤ L := Real.one_le_rpow hk1' (by positivity)
  have hL0 : 0 < L := by linarith
  have h7 : 0 < (k:ℝ) ^ (7 * A) := Real.rpow_pos_of_pos hkpos _
  set err := 10 * Ce * (k:ℝ) ^ (7 * A) * Real.exp (-u) with herr
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk1'
  have hBlog : (B:ℝ) ≤ A * Real.log k := hB
  have hclock (a : I) (l : ℕ) (hl : k₁.val ≤ l) (hl' : l ≤ k₂.val + 1)
      (ξ : Record K) := segment_change hq' hF hτ.le hτ' hγ
    (fun k x y ξ => signal_cov_nonneg h P k x y ξ) hR1 (ρ := (k:ℝ) ^ (-D))
      (Real.rpow_pos_of_pos hkpos _) hD2 (by
        rw [Real.rpow_neg hkpos.le, ← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos hkpos _)]
        exact hmD) htime ((tU a).memLp 2) hl hl' ξ
  have hϑ : Cc * ((k:ℝ) ^ (-D)) ^ g₁ = Cc * (k:ℝ) ^ (-(8 * A + 2)) := by
    rw [← Real.rpow_mul hkpos.le, neg_mul, hDg]
  simp only [← hCc, ← hg₁, hϑ] at hclock
  have ht2 : (Fintype.card I : ℝ) * ((k:ℝ) ^ (-(4 * A))) ^ 2 ≤ 1 := by
    have e1 : ((k:ℝ) ^ (-(4 * A))) ^ 2 = (k:ℝ) ^ (-(8 * A)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
      congr 1
      push_cast
      ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hkpos.le _)).trans ?_
    rw [← Real.rpow_add hkpos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hk1' (by linarith)
  have hexp : Real.exp (-(n:ℝ)) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  have hE : 0 < Real.exp (-u) := Real.exp_pos _
  -- the scales of a layer
  have G1 (l : Fin B) : Ce * (Cs * √(side l ^ (1 - 2 * η))) * (Cs * A * √(thick R (width l) *
      side l ^ (-(3:ℝ)) * A * thick R (width l) ^ (1 - 2 * η))) * u ^ (5/2 : ℝ) *
        √(2 * ((4 * k : ℕ) : ℝ)) ≤ (k:ℝ) ^ (0.51 : ℝ) := by
    have hσ0 : 0 < side l := by
      have h1 := (hco.side_ge l).1
      have h2 : 0 < 1 / (R:ℝ) := by
        have : (0:ℝ) < R := by exact_mod_cast hR1
        positivity
      linarith
    obtain ⟨t1, -, t3⟩ := thick_side hR1 hε0.le (hco.width_ge l) (hco.width_le l) (hco.side_ge l)
    have hAη : A * η ≤ 1/4000 := (mul_le_mul_of_nonneg_left hη' hA0.le).trans_eq hεA
    have hAη0 : 0 ≤ A * η := by positivity
    have t4 := scale_product hA hk1' hε0.le hη.le (by nlinarith) hσ0 t1 t3
    refine le_trans ?_ hch.scale
    have e1 : √(2 * ((4 * k : ℕ) : ℝ)) = √(8 * k) := by
      congr 1
      push_cast
      ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (zero_le_one.trans hu1) _)) (Real.sqrt_nonneg _)
    have t5 := mul_le_mul_of_nonneg_left t4 (by positivity : 0 ≤ Ce * (Cs ^ 2 * A))
    refine le_trans (le_of_eq ?_) (t5.trans_eq ?_) <;> ring
  -- the mass lost in the layers
  have G2 : Ce * (Fintype.card I + B) * Real.exp (-u) ≤ err := by
    have h1 : (Fintype.card I : ℝ) + B ≤ 2 * (k:ℝ) ^ (7 * A) :=
      (add_le_add hcard hBlog).trans hch.many
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCe0.le) hE.le
    have h3 : 0 ≤ Ce * (k:ℝ) ^ (7 * A) * Real.exp (-u) := by positivity
    refine h2.trans ?_
    rw [herr]
    linarith
  -- the segment
  have G3 : Fintype.card I * (8 * Real.exp (-(n:ℝ)) + Ce * Real.exp (-((k:ℝ) ^ (-(4 * A)) / (Ce *
      √(Cc * (k:ℝ) ^ (-(8 * A + 2)) * (12 * Cs ^ 2 * n ^ 2)))))) ≤ err := by
    have h1 := clock_level hch hCe0 hCs0 hCc0 hn3 hn1
    have h2 := Real.exp_le_exp.mpr (neg_le_neg h1)
    have h3 := mul_le_mul_of_nonneg_left h2 hCe0.le
    have h4 : 0 ≤ (k:ℝ) ^ (7 * A) * Real.exp (-u) := by positivity
    have h5 : 8 * Real.exp (-(n:ℝ)) + Ce * Real.exp (-((k:ℝ) ^ (-(4 * A)) / (Ce *
        √(Cc * (k:ℝ) ^ (-(8 * A + 2)) * (12 * Cs ^ 2 * n ^ 2))))) ≤ 10 * Ce * Real.exp (-u) := by
      have h6 := mul_le_mul_of_nonneg_right hCe hE.le
      linarith
    refine (mul_le_mul hcard h5 (by positivity) h7.le).trans_eq ?_
    rw [herr]
    ring
  obtain ⟨ζ, z1, z2, z3, z4, z5⟩ := engine P (signal i j _) ν.toMeasure
    (condExpKernel ν.toMeasure (past N p)) hq (correlated_signal h _) (past_mirror ν p) k₁.val
    (k₂.val + 1) (by have := Fin.le_def.mp hk₁₂; omega) k₂.isLt
    (fun l hl => signal_past _ (hpast l (Fin.le_def.mpr (by omega)))) B layer _ _ _ Cs u
    (Cc * (k:ℝ) ^ (-(8 * A + 2))) ((k:ℝ) ^ (-(4 * A))) L (300 * L ^ 2)⁻¹ ((k:ℝ) ^ (0.26 : ℝ))
    ((k:ℝ) ^ (0.51 : ℝ)) err n (4 * k) hCs0 hS hu1 (hcard.trans hch.exp)
    (mul_pos hCc0 (Real.rpow_pos_of_pos hkpos _)) (Real.rpow_pos_of_pos hkpos _) hn1 ht2 hL1 (by
      refine (mul_le_mul hcard ?_ (by positivity) h7.le).trans hch.size
      gcongr) (by positivity) (le_of_eq (by field_simp)) (Real.one_le_rpow hk1' (by norm_num))
    (Real.rpow_nonneg hkpos.le _) G1 (by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hBlog 2)
        (Real.rpow_nonneg hkpos.le _)).trans hch.layers) hclock G2 G3
  refine ⟨ζ, z1, z2, fun σ => z3.comp fun f => f σ, ?_, fun _ => 0, fun _ => Or.inl rfl, ?_,
    fun ξ _ l hl hl' r hr hr' => ?_⟩
  · refine z4.trans ?_
    rw [inv_inv]
    exact hch.lost
  · rw [P.mean_law]
    simp only [mul_zero, Finset.sum_const_zero]
    exact (Real.exp_pos _).le
  · have z6 := z5 ξ l hl hl' r hr hr'
    -- the prediction is the mean of the conditional law
    have hae (a : I) := predict_expected (R := R) (S := slab s w R) (i := i) (j := j) (ν := ν) vec p a
      (by rw [hUc]; exact (tU a).integrable)
    simp only [hUc] at hae ⊢
    refine (pair_version hae ζ _ r).trans_le (z6.trans ?_)
    rw [Real.rpow_mul hkpos.le]
    have e1 : ((k:ℝ) ^ (0.53 : ℝ)) ^ (2 * (r:ℝ)) = ((k:ℝ) ^ (0.53 : ℝ)) ^ (2 * r) := by
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    rw [e1]
    exact pow_le_pow_left₀ (by positivity) hch.final _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
