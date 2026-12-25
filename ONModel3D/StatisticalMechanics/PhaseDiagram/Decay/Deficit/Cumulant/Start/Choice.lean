module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start.Result

/-! The choice of the exponents for the start, slow/start.md, and the interface statement of module
五 of research/phase-diagram/work/deficit.md on the tables before the first report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start

open Finset MeasureTheory Filter

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The conditions on `n`. -/
structure Large (C B δ κ γ : ℝ) (n : ℕ) : Prop where
  one : 1 ≤ n
  low : C * (n:ℝ)^(-δ) ≤ 1
  high : (14*C)^B * (n:ℝ)^(-δ) ≤ 1
  gram : 175616 * (n:ℝ)^(-(δ/4)) ≤ 1
  mass : 48 ≤ ((n:ℝ)^κ)^γ

theorem eventually_large (C B : ℝ) {δ κ γ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, Large C B δ κ γ n := by
  have h (K s : ℝ) (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, K * (n:ℝ)^(-s) ≤ 1 := by
    have h1 := ((tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop).const_mul K
    rw [mul_zero] at h1
    exact h1.eventually_le_const one_pos
  have hm : Tendsto (fun n : ℕ => ((n:ℝ)^κ)^γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp ((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1, h C δ hδ, h _ δ hδ, h 175616 (δ/4) (by positivity),
    hm.eventually_ge_atTop 48] with n h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

theorem exp_large {x : ℝ} (hx : 48 ≤ x) : 2 * Real.exp (-x/2) ≤ 1 ∧ Real.exp (-x) ≤ 1/2 ∧
    2 * Real.exp (-x/2) * 6^9 ≤ Real.exp (-x/8) := by
  have h1 : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (2 * 6^9 : ℝ) ≤ Real.exp (3*x/8) := by
    calc (2 * 6^9 : ℝ) ≤ 2.7^18 := by norm_num
      _ ≤ Real.exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) h1 18
      _ = Real.exp 18 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-x/2) * Real.exp (3*x/8) = Real.exp (-x/8) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : 2 * Real.exp (-x/2) * 6^9 ≤ Real.exp (-x/8) := by
    rw [← h3]
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-x/2)).le
    linarith
  have h5 : Real.exp (-x/8) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h6 : 0 < Real.exp (-x/2) := Real.exp_pos _
  refine ⟨by nlinarith, ?_, h4⟩
  have h7 : Real.exp (-x) ≤ Real.exp (-x/2) := Real.exp_le_exp.2 (by linarith)
  nlinarith

/-- The common constants of the bounds of module 五. -/
theorem exists_bounded (h : Setting β ν i j) : ∃ c > (0:ℝ), c ≤ 1 ∧ ∃ B ≥ (0:ℝ), ∃ η₁ > (0:ℝ),
    ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ C ≥ (1:ℝ), Late i j ν η C₀ fun R =>
      ∀ w : ℝ, 1/R ≤ w → w ≤ 1 → Bounded i j ν R w C B c := by
  obtain ⟨c₁, hc₁, B, η₁, hη₁, h1⟩ := Count.cumulant_square h
  obtain ⟨c₂, hc₂, η₂, hη₂, h2⟩ := Count.cumulant_low h
  refine ⟨min 1 (min c₁ c₂), by positivity, min_le_left _ _, max B 0, le_max_right _ _, min η₁ η₂,
    by positivity, fun η hη hη' C₀ => ?_⟩
  obtain ⟨C₁, hC₁, R₁, hR₁⟩ := h1 η hη (hη'.trans (min_le_left _ _)) C₀
  obtain ⟨C₂, hC₂, R₂, hR₂⟩ := h2 η hη (hη'.trans (min_le_right _ _)) C₀
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), max (max R₁ R₂) 1, fun R hR hrec w hw hw1 => ?_⟩
  have hR0 : (0:ℝ) < R := by exact_mod_cast (le_max_right _ _).trans hR
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hc1 : min 1 (min c₁ c₂) ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hc2 : min 1 (min c₁ c₂) ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
  constructor
  · intro τ u hu hu1 r hr a
    have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
    have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    have h3 := hR₁ R (((le_max_left _ _).trans (le_max_left _ _)).trans hR) hrec w hw hw1 τ u hu hu1 r hr a
    refine h3.trans ?_
    have a1 : (C₁*r)^(B*r) ≤ (max C₁ C₂*r)^(max B 0*r) :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hC₁ hr1)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans
          (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (by positivity)) (by positivity))
    have a2 : w^(c₁*r) ≤ w^(min 1 (min c₁ c₂)*r) :=
      Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (mul_le_mul_of_nonneg_right hc1 (by positivity))
    have a3 : u^c₁ ≤ u^(min 1 (min c₁ c₂)) := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hc1
    gcongr
  · intro r hr a b τ u hu hu1
    have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
    have h3 := (hR₂ R (((le_max_right _ _).trans (le_max_left _ _)).trans hR) hrec w hw hw1 r hr a b).2
      τ u hu hu1
    refine h3.trans ?_
    have a2 : w^c₂ ≤ w^(min 1 (min c₁ c₂)) := Real.rpow_le_rpow_of_exponent_ge hw0 hw1 hc2
    have a3 : u^c₂ ≤ u^(min 1 (min c₁ c₂)) := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hc2
    have a4 : C₂ ≤ max C₁ C₂ := le_max_right _ _
    gcongr

/-- The tables before the first report. -/
theorem cumulant_start (h : Setting β ν i j) : CumulantStart i j ν := by
  classical
  obtain ⟨c, hc, hc1, B, hB, η₁, hη₁, hbd⟩ := exists_bounded h
  refine ⟨c/8, by positivity, η₁, hη₁, fun a ha ha1 => ?_⟩
  set δ := a * c / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨min (δ/16) (δ/(B+1)), by positivity, fun κ hκ hκ' γ hγ η hη hη' C₀ => ?_⟩
  obtain ⟨C, hC, R₁, hR₁⟩ := hbd η hη hη' C₀
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_large C B hδ0 hκ hγ)
  refine ⟨n₀, fun n hn => ⟨max R₁ n, fun R hR hrec g hgm hg01 hgπ => ?_⟩⟩
  have hL := hn₀ n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hL.one
  have hn0 : (0:ℝ) < n := by linarith
  have hnR : (n:ℝ) ≤ R := by exact_mod_cast (le_max_right _ _).trans hR
  have hR1 : 1 ≤ R := hL.one.trans ((le_max_right _ _).trans hR)
  have hR0 : (0:ℝ) < R := by linarith
  set w := (n:ℝ)^(-a) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hwR : 1/R ≤ w := by
    have h1 : (n:ℝ)^(-(1:ℝ)) ≤ w := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact (one_div_le_one_div_of_le hn0 hnR).trans ((one_div _).trans_le h1)
  have hH := hR₁ R ((le_max_left _ _).trans hR) hrec w hwR hw1
  have pw (s : ℝ) : w^s = (n:ℝ)^(-(a*s)) := by
    rw [hw, ← Real.rpow_mul hn0.le]; congr 1; ring
  set x := ((n:ℝ)^κ)^γ with hx
  obtain ⟨e1, e2, e3⟩ := exp_large hL.mass
  have hg : Density ν.toMeasure g := ⟨hgm, hg01, by linarith⟩
  have hε : 2 * √(1 - ∫ σ, g σ ∂ν.toMeasure) ≤ 2 * Real.exp (-x/2) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, hgπ.trans (le_of_eq ?_)⟩)
      two_pos.le
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  set ℓ := (n:ℝ)^κ with hℓ
  have hℓ1 : 1 ≤ ℓ := Real.one_le_rpow hn1 hκ.le
  set m' := 2 * ⌈ℓ⌉₊ + 3 with hm'
  have hm7 : (m':ℝ) ≤ 7 * ℓ := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ ℓ)).le
    rw [hm']; push_cast; linarith
  set t := w^(c/4) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := Real.rpow_le_one hw0.le hw1 (by positivity)
  have htn : t = (n:ℝ)^(-δ/1) := by rw [ht, pw]; congr 1; linarith [hδ]
  intro S E Q τ u hu hu1
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  set θ := u^(c/4) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := Real.rpow_le_one hu0.le hu1 (by positivity)
  have hC0 : 0 < C := by linarith
  have hsmall : Small (state ν.toMeasure) (scaled i j ν R (slab 1 w R)) (inside w R τ u) t θ
      (2 * m') 4 := by
    refine small_zero hH hR1 hw1 ht0.le ht1 hθ0.le hθ1 hu hu1 ?_ (fun r hr hrm => ?_) (le_of_eq ?_) τ
    · have e4 : w^c = t^3 * (n:ℝ)^(-δ) := by
        rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le, pw, pw, ← Real.rpow_add hn0]
        congr 1; push_cast; linarith [hδ]
      calc C * w^c = t^3 * (C * (n:ℝ)^(-δ)) := by rw [e4]; ring
        _ ≤ t^3 * 1 := mul_le_mul_of_nonneg_left hL.low (by positivity)
        _ = _ := mul_one _
    · have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      have e5 : (C*r)^(B*r) * w^(c*r) = ((C*r)^B * w^c)^r := by
        have a1 : (C*r)^(B*r) = ((C*r)^B)^r := by
          rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        have a2 : w^(c*r) = (w^c)^r := by rw [Real.rpow_mul hw0.le, Real.rpow_natCast]
        rw [a1, a2, mul_pow]
      rw [e5]
      refine pow_le_pow_left₀ (by positivity) ?_ r
      have hrL : C * r ≤ 14 * C * ℓ := by
        have : (r:ℝ) ≤ 2 * m' := by exact_mod_cast hrm
        nlinarith
      have hκB : κ * B ≤ δ := by
        have h1 : κ * (B+1) ≤ δ := by
          rw [← le_div_iff₀ (by positivity)]; exact hκ'.trans (min_le_right _ _)
        nlinarith
      calc (C*r)^B * w^c ≤ (14*C*ℓ)^B * w^c := by gcongr
        _ = (14*C)^B * ((n:ℝ)^(κ*B) * w^c) := by
            rw [Real.mul_rpow (by positivity) (by positivity), hℓ, ← Real.rpow_mul hn0.le]; ring
        _ ≤ (14*C)^B * ((n:ℝ)^(-δ) * t) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [pw, htn, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
            refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
            have : a * c = 4 * δ := by linarith [hδ]
            rw [this]; linarith
        _ = ((14*C)^B * (n:ℝ)^(-δ)) * t := by ring
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right hL.high ht0.le
        _ = t := one_mul t
    · rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; congr 1; push_cast; ring
  have hθu : θ ≤ u^(c/8) := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
  constructor
  · intro r hr hr3 b
    refine (start_low hg hsmall ht0.le ht1 hθ0.le hε e1 (by omega) (by norm_num) hr hr3 b).trans ?_
    calc 2 * Real.exp (-x/2) * (6^9 * θ) = 2 * Real.exp (-x/2) * 6^9 * θ := by ring
      _ ≤ Real.exp (-x/8) * u^(c/8) := mul_le_mul e3 hθu hθ0.le (Real.exp_pos _).le
  · intro r hr hrL b
    have hrc : r ≤ ⌈ℓ⌉₊ := by exact_mod_cast hrL.trans (Nat.le_ceil ℓ)
    have h1 := start_gram hg hsmall ht0.le hθ0.le (hε.trans e1) le_rfl (by omega : 3 ≤ m')
      (by omega : 2 * r ≤ m') b
    have hb : 4 * r * (2 * (2 * m' : ℝ)^3 * t) ≤ w^(c/8) := by
      have a1 : (r:ℝ) ≤ ℓ := hrL
      have a2 : ℓ^4 = (n:ℝ)^(4*κ) := by
        rw [hℓ, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
      have hκ4 : 4 * κ ≤ δ/4 := by have := hκ'.trans (min_le_left _ _); linarith
      calc 4 * r * (2 * (2 * m' : ℝ)^3 * t) ≤ 4 * ℓ * (2 * (2 * (7*ℓ))^3 * t) := by gcongr
        _ = 21952 * ℓ^4 * t := by ring
        _ ≤ 175616 * ((n:ℝ)^(δ/4) * t) := by
            rw [a2, mul_assoc]
            have a3 := Real.rpow_le_rpow_of_exponent_le hn1 hκ4
            have a4 : 0 ≤ (n:ℝ)^(4*κ) * t := by positivity
            have a5 : (n:ℝ)^(4*κ) * t ≤ (n:ℝ)^(δ/4) * t := mul_le_mul_of_nonneg_right a3 ht0.le
            linarith
        _ = 175616 * (n:ℝ)^(-(δ/4)) * w^(c/8) := by
            rw [htn, pw, mul_assoc, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
            congr 2; linarith [hδ]
        _ ≤ 1 * w^(c/8) := mul_le_mul_of_nonneg_right hL.gram (by positivity)
        _ = _ := one_mul _
    have hX : 0 ≤ (4 * r * (2 * (2 * m' : ℝ)^3 * t))^r * θ := by positivity
    refine (Real.rpow_le_rpow (Schatten.norm_nonneg _ _) h1 (by norm_num)).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hX]
    refine mul_le_mul ?_ hθu hθ0.le (by positivity)
    rw [Real.rpow_mul hw0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hb r

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start
end
