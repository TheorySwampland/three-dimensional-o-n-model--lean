module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The multiscale iteration at the end of ward/peak.md: a bound with a loss
given by the ratio of a nonincreasing function over one logarithmic step
becomes a pointwise bound with a subpolynomial loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open Filter

/-- The scales `T (j+1) = T j * (Nat.log 2 (T j)) ^ p` starting at `R`. -/
def chain (p R : ℕ) : ℕ → ℕ
  | 0 => R
  | j+1 => chain p R j * Nat.log 2 (chain p R j) ^ p

theorem le_chain {R : ℕ} (hR : 2 ≤ R) (p j : ℕ) : R ≤ chain p R j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have h1 : 1 ≤ Nat.log 2 (chain p R j) := Nat.log_pos (by norm_num) (hR.trans ih)
    exact ih.trans (Nat.le_mul_of_pos_right _ (pow_pos h1 p))

theorem log_le_sq {R T : ℕ} (hT : 1 ≤ T) (hL : 3 ≤ Real.log R) (h : (T:ℝ) ≤ (R:ℝ)^2) :
    (Nat.log 2 T : ℝ) ≤ Real.log R ^ 2 := by
  have h1 : (Nat.log 2 T : ℝ) ≤ Real.logb 2 T := by
    simpa using Real.natLog_le_logb T 2
  have h2 : Real.log T ≤ 2 * Real.log R := by
    have := Real.log_le_log (by exact_mod_cast hT) h
    simpa [Real.log_pow] using this
  have h3 := Real.log_two_gt_d9
  have h4 : Real.logb 2 T ≤ 3 * Real.log R := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

theorem chain_le {p R k : ℕ} (hR : 2 ≤ R) (hL : 3 ≤ Real.log R)
    (hk : (R:ℝ) * (Real.log R ^ (2*p)) ^ k ≤ (R:ℝ)^2) (j : ℕ) (hj : j ≤ k) :
    (chain p R j : ℝ) ≤ R * (Real.log R ^ (2*p)) ^ j := by
  induction j with
  | zero => simp [chain]
  | succ j ih =>
    have hE : (1:ℝ) ≤ Real.log R ^ (2*p) := one_le_pow₀ (by linarith)
    have h1 := ih (by omega)
    have h2 : (chain p R j : ℝ) ≤ (R:ℝ)^2 := h1.trans <| le_trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE (by omega)) (by positivity)) hk
    have h3 := log_le_sq (by have := le_chain hR p j; omega) hL h2
    have h4 : (Nat.log 2 (chain p R j) : ℝ) ^ p ≤ Real.log R ^ (2*p) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h3 p
    calc (chain p R (j+1) : ℝ)
        = chain p R j * (Nat.log 2 (chain p R j) : ℝ) ^ p := by simp [chain]
      _ ≤ R * (Real.log R ^ (2*p)) ^ j * Real.log R ^ (2*p) := by gcongr
      _ = R * (Real.log R ^ (2*p)) ^ (j+1) := by ring

/-- A product of `k` ratios has a factor at least the `k`-th root of its lower bound. -/
theorem exists_ratio {x : ℕ → ℝ} {θ : ℝ} {k : ℕ} (hθ : 0 ≤ θ) (hx : ∀ j, 0 < x j)
    (h : θ ^ k * x 0 < x k) : ∃ j < k, θ ≤ x (j+1) / x j := by
  by_contra! hn
  have : ∀ j ≤ k, x j ≤ θ ^ j * x 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h1 := (div_lt_iff₀ (hx j)).1 (hn j (by omega))
      calc x (j+1) ≤ θ * x j := h1.le
        _ ≤ θ * (θ ^ j * x 0) := mul_le_mul_of_nonneg_left (ih (by omega)) hθ
        _ = θ ^ (j+1) * x 0 := by ring
  exact absurd (this k le_rfl) (not_le.2 h)

/-- The last step at one scale, with `s = √(L * log L)`. -/
theorem lower {F c' s θ T L R : ℝ} {n p q : ℕ} (hc' : 0 < c') (hR : 0 < R) (hT : 0 < T)
    (hn : 1 ≤ n) (hθ : Real.exp (-(10*s)) ≤ θ) (hTR : T ≤ R * Real.exp (2*p*s))
    (hnL : (n:ℝ) ≤ L ^ 2) (hL0 : 0 ≤ L) (hL : L ≤ Real.exp s)
    (h : c' * θ^2 / (T^4 * (n:ℝ)^q) ≤ F) :
    c' * R^(-4:ℤ) * Real.exp (-(20+8*p+2*q) * s) ≤ F := by
  refine le_trans ?_ h
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : T^4 ≤ R^4 * Real.exp (8*p*s) := by
    calc T^4 ≤ (R * Real.exp (2*p*s))^4 := pow_le_pow_left₀ hT.le hTR 4
      _ = R^4 * Real.exp (8*p*s) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have h2 : (n:ℝ)^q ≤ Real.exp (2*q*s) := by
    calc (n:ℝ)^q ≤ ((Real.exp s)^2)^q :=
          pow_le_pow_left₀ hn0.le (hnL.trans (pow_le_pow_left₀ hL0 hL 2)) q
      _ = Real.exp (2*q*s) := by
        rw [← pow_mul, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (-(20*s)) ≤ θ^2 := by
    calc Real.exp (-(20*s)) = Real.exp (-(10*s))^2 := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      _ ≤ θ^2 := pow_le_pow_left₀ (Real.exp_pos _).le hθ 2
  have h4 : T^4 * (n:ℝ)^q ≤ R^4 * Real.exp (8*p*s) * Real.exp (2*q*s) := by gcongr
  rw [le_div_iff₀ (by positivity)]
  have h5 : R^(-4:ℤ) * R^4 = 1 := by
    rw [zpow_neg]; exact inv_mul_cancel₀ (by positivity)
  calc c' * R^(-4:ℤ) * Real.exp (-(20+8*p+2*q) * s) * (T^4 * (n:ℝ)^q)
      ≤ c' * R^(-4:ℤ) * Real.exp (-(20+8*p+2*q) * s) *
          (R^4 * Real.exp (8*p*s) * Real.exp (2*q*s)) := by gcongr
    _ = c' * (R^(-4:ℤ) * R^4) *
          (Real.exp (-(20+8*p+2*q) * s) * Real.exp (8*p*s) * Real.exp (2*q*s)) := by ring
    _ = c' * Real.exp (-(20*s)) := by
      rw [h5, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ c' * θ^2 := by gcongr

/-- The number of steps `k` for `L = log R` and `l = log L`. -/
theorem exists_step {L l : ℝ} (hl : 0 < l) (hlL : l ≤ L) :
    ∃ k : ℕ, 1 ≤ k ∧ k * l ≤ √(L*l) ∧ L ≤ 2 * k * √(L*l) := by
  have hL : 0 < L := hl.trans_le hlL
  have h1 : √(L/l) * l = √(L*l) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp
  have h2 : √(L/l) * √(L*l) = L := by
    rw [← Real.sqrt_mul (by positivity), show L/l*(L*l) = L^2 by field_simp,
      Real.sqrt_sq hL.le]
  have h3 : 1 ≤ √(L/l) := by
    rw [Real.one_le_sqrt, le_div_iff₀ hl]; linarith
  have h4 : 1 ≤ ⌊√(L/l)⌋₊ := (Nat.one_le_floor_iff _).2 h3
  have h5 := Nat.floor_le (Real.sqrt_nonneg (L/l))
  have h6 := Nat.lt_floor_add_one (√(L/l))
  have h4' : (1:ℝ) ≤ ⌊√(L/l)⌋₊ := by exact_mod_cast h4
  refine ⟨⌊√(L/l)⌋₊, h4, h1 ▸ mul_le_mul_of_nonneg_right h5 hl.le, ?_⟩
  calc L = √(L/l) * √(L*l) := h2.symm
    _ ≤ 2 * ⌊√(L/l)⌋₊ * √(L*l) := by gcongr; linarith

theorem iterate {g F : ℕ → ℝ} {c c' : ℝ} {p q T₀ : ℕ} (hc : 0 < c) (hc' : 0 < c')
    (hg : ∀ R : ℕ, 1 ≤ R → c / (R:ℝ)^2 ≤ g R)
    (hgm : ∀ m n : ℕ, 1 ≤ m → m ≤ n → g n ≤ g m)
    (hFm : ∀ m n : ℕ, 1 ≤ m → m ≤ n → F n ≤ F m)
    (h : ∀ T : ℕ, T₀ ≤ T → c' * (g (T * Nat.log 2 T ^ p) / g T)^2 /
      ((T:ℝ)^4 * (Nat.log 2 T : ℝ)^q) ≤ F T) :
    ∃ a > 0, ∃ C > 0, ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      a * (R:ℝ)^(-4:ℤ) * Real.exp (-C * Real.sqrt (Real.log R * Real.log (Real.log R))) ≤ F R := by
  have hR := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hR
  have hsmall : ∀ᶠ x : ℝ in atTop, (4*(p:ℝ)^2+1) * Real.log x ≤ x := by
    have := Real.isLittleO_log_id_atTop.bound (c := (4*(p:ℝ)^2+1)⁻¹) (by positivity)
    filter_upwards [this, eventually_ge_atTop 1] with x hx h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (Real.log_nonneg h1),
      abs_of_nonneg (by linarith), inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
    linarith
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 <|
    ((hlog.eventually_ge_atTop 3).and (hlog.eventually hsmall)).and
      ((hR.eventually_gt_atTop (g 1 / c)).and
        ((eventually_ge_atTop T₀).and (eventually_ge_atTop 2)))
  refine ⟨c', hc', 20+8*p+2*q, by positivity, R₀, fun R hRR => ?_⟩
  obtain ⟨⟨hL, hpl⟩, hgR, hRT, hR2⟩ := hR₀ R hRR
  simp only [Function.comp_apply] at hL hpl
  have hRpos : (0:ℝ) < R := by positivity
  have hexp : Real.exp (Real.log R) = R := Real.exp_log hRpos
  set L := Real.log R
  have hL0 : 0 < L := by linarith
  have hl : 0 < Real.log L := Real.log_pos (by linarith)
  have hlL : Real.log L ≤ L := by nlinarith [sq_nonneg (p:ℝ)]
  obtain ⟨k, hk1, hkl, hkL⟩ := exists_step hl hlL
  have hs2 : √(L * Real.log L)^2 = L * Real.log L := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √(L * Real.log L) := Real.sqrt_nonneg _
  set s := √(L * Real.log L)
  have hls : Real.log L ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hps : 2*p*s ≤ L := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hL0.le two_ne_zero]
    nlinarith
  have hpow : ∀ j ≤ k, (L^(2*p))^j ≤ Real.exp (2*p*s) := by
    intro j hj
    have hj' : (j:ℝ) ≤ k := by exact_mod_cast hj
    calc (L^(2*p))^j = Real.exp (2*p*(j*Real.log L)) := by
          rw [← pow_mul, ← Real.exp_log (pow_pos hL0 (2*p*j)), Real.log_pow]
          congr 1; push_cast; ring
      _ ≤ _ := by gcongr; exact (by gcongr : (j:ℝ) * Real.log L ≤ k * Real.log L).trans hkl
  have hRk : (R:ℝ) * (L^(2*p))^k ≤ (R:ℝ)^2 := by
    rw [sq]
    gcongr
    exact (hpow k le_rfl).trans ((Real.exp_le_exp.2 hps).trans_eq hexp)
  have hchain := chain_le hR2 hL hRk
  have hge := le_chain hR2 p
  have hchain2 : ∀ j ≤ k, (chain p R j : ℝ) ≤ (R:ℝ)^2 := fun j hj =>
    (hchain j hj).trans <| (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) hj) hRpos.le).trans hRk
  have hpos : ∀ j, 0 < g (chain p R j) := fun j => by
    have := hge j
    have h0 : (0:ℝ) < chain p R j := by exact_mod_cast (by omega : 0 < chain p R j)
    exact (by positivity : 0 < c / (chain p R j : ℝ)^2).trans_le (hg _ (by omega))
  have hθk : Real.exp (-(10*s))^k * g (chain p R 0) < g (chain p R k) := by
    have h0 : (0:ℝ) < chain p R k := by
      exact_mod_cast (by have := hge k; omega : 0 < chain p R k)
    have h1 : c / (R:ℝ)^4 ≤ g (chain p R k) := by
      refine le_trans ?_ (hg _ (by have := hge k; omega))
      gcongr
      calc (chain p R k : ℝ)^2 ≤ ((R:ℝ)^2)^2 := by gcongr; exact hchain2 k le_rfl
        _ = (R:ℝ)^4 := by ring
    have h2 : Real.exp (-(10*s))^k ≤ ((R:ℝ)^5)⁻¹ := by
      rw [← hexp, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_neg]
      gcongr
      push_cast
      linarith
    refine lt_of_lt_of_le ?_ h1
    calc Real.exp (-(10*s))^k * g (chain p R 0) ≤ ((R:ℝ)^5)⁻¹ * g 1 :=
          mul_le_mul h2 (hgm 1 R le_rfl (by omega)) (hpos 0).le (by positivity)
      _ < c / (R:ℝ)^4 := by
        rw [inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        rw [div_lt_iff₀ hc] at hgR
        have : 0 < (R:ℝ)^4 := by positivity
        nlinarith
  obtain ⟨j, hj, hθ⟩ := exists_ratio (x := fun j => g (chain p R j)) (Real.exp_pos _).le hpos hθk
  have hj1 := hge j
  refine (lower (n := Nat.log 2 (chain p R j)) (T := chain p R j) (L := L) hc' hRpos ?_ ?_ hθ ?_ ?_
    hL0.le ?_ (h _ (hRT.trans hj1))).trans (hFm _ _ (by omega) hj1)
  · exact_mod_cast (by omega : 0 < chain p R j)
  · exact Nat.log_pos (by norm_num) (hR2.trans hj1)
  · exact (hchain j hj.le).trans (by gcongr; exact hpow j hj.le)
  · exact log_le_sq (by omega) hL (hchain2 j hj.le)
  · exact (Real.exp_log hL0).symm.le.trans (Real.exp_le_exp.2 hls)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
