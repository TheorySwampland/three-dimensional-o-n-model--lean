module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Cross
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Lock
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Lower
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Recursion
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Threshold
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sampling of the center of an ordinary free cube when the pressure
increase of a rotation is small compared to the reciprocal logarithm,
center-plane/tilt-cost.md, lines 62–125, and center/decay.md, lines 61–92 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open Filter
open scoped Topology

variable {N : ℕ+} {i j : Fin N}


/-- The part of the end bound which does not depend on the section. -/
private def budget (N : ℕ+) (β : ℝ) (l : ℕ) : ℝ :=
  155520 * β * (Real.sqrt l * Real.log l^2) + l * Real.log l + 72 * l +
    648 * β * Real.exp (12 * β) * Real.sqrt (12 * N)

private theorem budget_tendsto (N : ℕ+) (β : ℝ) :
    Tendsto (fun l : ℕ => budget N β l / (l : ℝ) - 2 * Real.log (l : ℝ)) atTop atBot := by
  have hn : Tendsto (fun l : ℕ => (l : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hn
  have h1 : Tendsto (fun x : ℝ => Real.log x^2 / Real.sqrt x) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := 1/2) 2 (by norm_num)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards with x
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.log x) 2]
    norm_num
  have h2 := (h1.comp hn).const_mul (155520 * β)
  have h3 := tendsto_const_div_atTop_nhds_zero_nat
    (648 * β * Real.exp (12 * β) * Real.sqrt (12 * N))
  have h4 : Tendsto (fun l : ℕ => 155520 * β * (Real.log l^2 / Real.sqrt l) +
      648 * β * Real.exp (12 * β) * Real.sqrt (12 * N) / l + 72) atTop (𝓝 (155520 * β * 0 + 0 + 72)) :=
    (h2.add h3).add_const 72
  refine (h4.add_atBot (tendsto_neg_atTop_atBot.comp hlog)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hs : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt hl'.le
  have hs0 : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl'
  have h5 : Real.sqrt l * Real.log l^2 / l = Real.log l^2 / Real.sqrt l := by
    rw [div_eq_div_iff hl'.ne' hs0.ne']
    calc
      Real.sqrt l * Real.log l^2 * Real.sqrt l = Real.log l^2 * (Real.sqrt l * Real.sqrt l) := by ring
      _ = _ := by rw [hs]
  simp only [Function.comp_apply, budget, add_div]
  rw [mul_div_assoc _ (Real.sqrt l * Real.log l^2), h5, mul_div_cancel_left₀ _ hl'.ne',
    mul_div_cancel_right₀ _ hl'.ne']
  ring

/-- The bound of one large cube, uniform in the extension. -/
private theorem end_le (hq : QuadraticLower N i j) (hij : i ≠ j) {β K : ℝ} (hβ : 0 < β)
    (hr : HasRate β i j) (hb : RateBounded β i j K) (k : Fin 3) {L : ℕ} (hL : 2 ≤ L) {M : ℕ}
    [NeZero M] (hM : 2 * L + 1 ∣ M)
    (hs : rate β i j M ((L : ℝ)^(-(1/4) : ℝ)) * Real.log L ≤ 1 / 5832) (m : ℕ) :
    Prism.cross (Prism.spin N (LayerChain.face k L) hβ.le).pressure L m ≤ budget N β L := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have hL0 : (0 : ℝ) < L := zero_lt_one.trans hL1
  let a := (L : ℝ)^(-(1/4) : ℝ)
  have ha0 : 0 < a := Real.rpow_pos_of_pos hL0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1.le (by norm_num)
  have ha2 : a^2 * Real.sqrt L = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    norm_num
  let y := Real.log L
  have hy : 0 < y := Real.log_pos hL1
  let g := rate β i j M a + 1 / (5832 * y)
  have hrate := hb M a ha0 ha1
  have hg0 : 0 ≤ g := add_nonneg hrate.1 (by positivity)
  have hg : ∀ᶠ n : ℕ in atTop, prismGain β i j (n + 1) M a ≤ g :=
    ((hr M a ha0 ha1).eventually (gt_mem_nhds (lt_add_of_pos_right _ (by positivity)))).mono
      fun _ h => h.le
  have hgy : g * y ≤ 1 / 2916 := by
    have h1 : 1 / (5832 * y) * y = 1 / 5832 := by field_simp
    have h2 : g * y = rate β i j M a * y + 1 / (5832 * y) * y := add_mul _ _ _
    rw [h2, h1]
    linarith only [hs]
  have hl : (0 : ℝ) < 1 / L := by positivity
  have hH : 1 / (L : ℝ) ≤ (L : ℝ)^8 :=
    ((div_le_one hL0).mpr hL1.le).trans (one_le_pow₀ hL1.le)
  have hmain := cross_le hq hij hβ.le ha0 ha1 k hL hM hg0 hg m hl hH
  refine hmain.trans ?_
  have hlog : Real.log ((L : ℝ)^8) - Real.log (1 / (L : ℝ)) = 9 * y := by
    rw [Real.log_pow, one_div, Real.log_inv]
    push_cast
    ring
  have hlock : LayerBridge.Capacity.lock i ((L : ℝ)^8) ≤ Real.sqrt (12 * N) / (L : ℝ)^2 := by
    refine (lock_le_rate i (one_le_pow₀ hL1.le)).trans_eq ?_
    rw [show (L : ℝ)^8 = ((L : ℝ)^4)^2 by ring, Real.sqrt_sq (by positivity),
      show (L : ℝ)^4 = ((L : ℝ)^2)^2 by ring, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by positivity)]
  have hW : (2 * (L : ℝ) + 1)^2 ≤ 9 * (L : ℝ)^2 := by
    nlinarith only [hL1, hL0]
  have hW1 : 2 * (L : ℝ) + 1 ≤ 3 * L := by linarith only [hL1]
  rw [hlog]
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hinv : 1 / a^2 = Real.sqrt L := by
    rw [div_eq_iff (by positivity), mul_comm]
    exact ha2.symm
  have h1 : 2 * (26 * β * (2 * (L : ℝ) + 1)^2 + L * ((2 * (L : ℝ) + 1)^2 * (a^2 / 2 * g) +
      β * (2 * (2 * (L : ℝ) + 1)))) / (L * a)^2 ≤ 480 * β * Real.sqrt L + 9 * L * g := by
    have h2 : 2 * (26 * β * (2 * (L : ℝ) + 1)^2 + L * ((2 * (L : ℝ) + 1)^2 * (a^2 / 2 * g) +
        β * (2 * (2 * (L : ℝ) + 1)))) ≤ 480 * β * (L : ℝ)^2 + 9 * (L : ℝ)^3 * (a^2 * g) := by
      have h3 := mul_le_mul_of_nonneg_left hW hβ.le
      have h4 := mul_le_mul_of_nonneg_right hW (mul_nonneg hL0.le (mul_nonneg (sq_nonneg a) hg0))
      have h5 := mul_le_mul_of_nonneg_left hW1 (mul_nonneg hβ.le hL0.le)
      nlinarith only [h3, h4, h5]
    refine (div_le_div_of_nonneg_right h2 (sq_nonneg _)).trans_eq ?_
    rw [← hinv]
    field_simp
  have h6 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (9 * y))
  have h7 : 9 * (L : ℝ) * g * (9 * y)^2 ≤ L * y / 4 := by
    have h8 := mul_le_mul_of_nonneg_left hgy (show 0 ≤ 729 * ((L : ℝ) * y) by positivity)
    calc
      9 * (L : ℝ) * g * (9 * y)^2 = 729 * ((L : ℝ) * y) * (g * y) := by ring
      _ ≤ 729 * ((L : ℝ) * y) * (1 / 2916) := h8
      _ = _ := by ring
  have h9 : (2 * (L : ℝ) + 1)^2 * (1 / L + 1 / L) ≤ 18 * L := by
    refine (mul_le_mul_of_nonneg_right hW (by positivity)).trans_eq ?_
    field_simp
    ring
  have h10 : 6 * β * (2 * (L : ℝ) + 1)^2 * (Real.exp (2 * (6 * β)) *
      LayerBridge.Capacity.lock i ((L : ℝ)^8)) ≤
        54 * β * Real.exp (12 * β) * Real.sqrt (12 * N) := by
    calc
      _ ≤ 6 * β * (9 * (L : ℝ)^2) * (Real.exp (2 * (6 * β)) * (Real.sqrt (12 * N) / (L : ℝ)^2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hW (by positivity))
          (mul_le_mul_of_nonneg_left hlock (Real.exp_pos _).le)
          (mul_nonneg (Real.exp_pos _).le (LayerBridge.Capacity.lock_nonneg _ _)) (by positivity)
      _ = _ := by
        rw [show 2 * (6 * β) = 12 * β by ring]
        field_simp
        ring
  have h11 : budget N β L = 155520 * β * (Real.sqrt L * y^2) + L * y + 72 * L +
      648 * β * Real.exp (12 * β) * Real.sqrt (12 * N) := rfl
  rw [h11]
  nlinarith only [h6, h7, h9, h10]

/-- A small pressure increase in sections which are multiples of the width of
the cube gives the sampling rate at its center. -/
theorem rate_of_section (hij : i ≠ j) {β K : ℝ} (hβ : 0 < β)
    (hr : HasRate β i j) (hb : RateBounded β i j K)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∃ (M : ℕ) (_ : NeZero M), 2 * L + 1 ∣ M ∧
      rate β i j M ((L : ℝ)^(-(1/4) : ℝ)) * Real.log L ≤ ε) (k : Fin 3) :
    Prism.Spectrum.Rate N hβ.le k id := by
  refine Prism.Spectrum.rate_of_end_bound (q := budget N β) ?_ (budget_tendsto N β)
  filter_upwards [hs (1 / 5832) (by norm_num), eventually_ge_atTop 2] with L hL h2 m
  obtain ⟨M, hM0, hM, hL⟩ := hL
  exact end_le (quadraticLower hij) hij hβ hr hb k h2 hM hL m

/-- The same conclusion from the two comparisons of the recursion. -/
theorem rate_of_bounds (hij : i ≠ j) {β K : ℝ} (hβ : 0 < β)
    (hr : HasRate β i j) (hb : RateBounded β i j K) (hf : FrequencyBound β i j)
    (hc : ChargeBound β i j) (k : Fin 3) : Prism.Spectrum.Rate N hβ.le k id :=
  rate_of_section hij hβ hr hb (fun _ hε => exists_section hb hr hf hc hε) k

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
