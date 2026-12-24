module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Iterate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The recursion between two transverse scales,
uniform-phase-diagram/center/decay.md, lines 48–59, and enlarge.md,
lines 19–29. With 426 orthogonal planes the pressure increase is smaller
than any multiple of the reciprocal logarithm of the rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large

open Filter
open scoped Topology

variable {N : ℕ+} (β : ℝ) (i j : Fin N)

/-- The pressure increase is bounded by the curvature at a transverse frequency
which is a fixed power of the rotation. -/
def FrequencyBound : Prop :=
  ∀ a : ℝ, 0 < a → a < 4/1701 → ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ᶠ m in atTop,
      prismGain β i j (side m) (side k) t ≤
        stiffness β i j (side m) (side k) ⌈t^(-a)⌉₊ + C * t^δ + ε

/-- The curvatures of 426 orthogonal planes are bounded together by the
pressure increase of one plane at a larger rotation. -/
def ChargeBound : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) [NeZero M] (q : ℕ) (η ε : ℝ), 1 ≤ q → 2 * q ∣ M → 0 < η → η ≤ 1 →
    0 < ε → ε ≤ 1/4 → ∀ ε' : ℝ, 0 < ε' → ∀ᶠ m in atTop,
      426 * stiffness β i j (side m) M q ≤
        (1 + ε) * rate β i j M η + C / (ε^2 * (q * η)^2) + ε'

/-- The pressure per time step converges on every section. -/
def HasRate : Prop :=
  ∀ (M : ℕ) [NeZero M] (t : ℝ), 0 < t → t ≤ 1 →
    Tendsto (fun n : ℕ => prismGain β i j (n + 1) M t) atTop (𝓝 (rate β i j M t))

/-- Uniform bounds on the normalized pressure increase. -/
def RateBounded (K : ℝ) : Prop :=
  ∀ (M : ℕ) [NeZero M] (t : ℝ), 0 < t → t ≤ 1 → 0 ≤ rate β i j M t ∧ rate β i j M t ≤ K

/-- The pressure increase in large sections. -/
def bulkRate (t : ℝ) : ℝ := limsup (fun k : ℕ => rate β i j (side k) t) atTop

theorem dvd_side {q : ℕ} (hq : 0 < q) : ∀ᶠ k in atTop, 2 * q ∣ side k := by
  filter_upwards [eventually_ge_atTop q] with k hk
  exact Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial hq hk)

theorem tendsto_side : Tendsto side atTop atTop :=
  tendsto_atTop_mono (fun k => (Nat.self_le_factorial k).trans
    (Nat.le_mul_of_pos_left _ two_pos)) tendsto_id

variable {β i j}

theorem HasRate.side (h : HasRate β i j) (M : ℕ) [NeZero M] {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    Tendsto (fun m : ℕ => prismGain β i j (side m) M t) atTop (𝓝 (rate β i j M t)) := by
  have hs : Tendsto (fun m : ℕ => Large.side m - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp tendsto_side
  refine ((h M t ht h1).comp hs).congr fun m => ?_
  have he (n : ℕ) (hn : NeZero n) : prismGain β i j (n - 1 + 1) M t = prismGain β i j n M t := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne
    rfl
  exact he _ _

section Bulk

variable {K : ℝ} (hb : RateBounded β i j K)

include hb

theorem RateBounded.isBounded {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ => rate β i j (Large.side k) t) :=
  isBoundedUnder_of ⟨K, fun _ => (hb _ t ht h1).2⟩

theorem RateBounded.isCobounded {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ => rate β i j (Large.side k) t) :=
  (isBoundedUnder_of ⟨0, fun _ => (hb _ t ht h1).1⟩ :
    IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le

theorem RateBounded.bulk_nonneg {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : 0 ≤ bulkRate β i j t :=
  le_limsup_of_frequently_le (Frequently.of_forall fun _ => (hb _ t ht h1).1)
    (hb.isBounded ht h1)

theorem RateBounded.bulk_le {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : bulkRate β i j t ≤ K :=
  limsup_le_of_le (hb.isCobounded ht h1) (Eventually.of_forall fun _ => (hb _ t ht h1).2)

theorem bulk_step (hr : HasRate β i j) (hf : FrequencyBound β i j) (hc : ChargeBound β i j)
    {a b ε : ℝ} (hb0 : 0 < b) (hba : b < a) (ha : a < 4/1701) (hε : 0 < ε) (hε1 : ε ≤ 1/4) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      bulkRate β i j t ≤ (1 + ε) / 426 * bulkRate β i j (t^b) + C * t^δ := by
  obtain ⟨δ, hδ, C₁, h₁⟩ := hf a (hb0.trans hba) ha
  obtain ⟨C₂, h₂⟩ := hc
  refine ⟨min δ (2 * (a - b)), lt_min hδ (mul_pos two_pos (sub_pos.mpr hba)),
    |C₁| + |C₂| / (426 * ε^2), fun t ht ht1 => ?_⟩
  let q := ⌈t^(-a)⌉₊
  let η := t^b
  have hη : 0 < η := Real.rpow_pos_of_pos ht b
  have hη1 : η ≤ 1 := Real.rpow_le_one ht.le ht1 hb0.le
  have hq : 1 ≤ q := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos ht _)
  have hqη : t^(-(a - b)) ≤ q * η := by
    have he : t^(-(a - b)) = t^(-a) * η := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hη.le
  have hsq : 1 / (q * η)^2 ≤ t^(2 * (a - b)) := by
    have h0 : 0 < t^(-(a - b)) := Real.rpow_pos_of_pos ht _
    refine (one_div_le_one_div_of_le (pow_pos h0 2) (pow_le_pow_left₀ h0.le hqη 2)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, one_div, ← Real.rpow_neg ht.le]
    congr 1
    push_cast
    ring
  let F := C₁ * t^δ + C₂ / (426 * ε^2) * (1 / (q * η)^2)
  have hF : F ≤ (|C₁| + |C₂| / (426 * ε^2)) * t^(min δ (2 * (a - b))) := by
    have h3 : t^δ ≤ t^(min δ (2 * (a - b))) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (min_le_left _ _)
    have h4 : 1 / (q * η)^2 ≤ t^(min δ (2 * (a - b))) :=
      hsq.trans (Real.rpow_le_rpow_of_exponent_ge ht ht1 (min_le_right _ _))
    have h5 : 0 ≤ t^δ := Real.rpow_nonneg ht.le _
    have h6 : 0 ≤ 1 / (q * η)^2 := by positivity
    have h7 : C₂ / (426 * ε^2) ≤ |C₂| / (426 * ε^2) :=
      div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    rw [add_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_right (le_abs_self _) h5).trans
      (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)))
      ((mul_le_mul_of_nonneg_right h7 h6).trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
  have hstep (ε' : ℝ) (hε' : 0 < ε') : ∀ᶠ k in atTop,
      rate β i j (Large.side k) t ≤
        (1 + ε) / 426 * rate β i j (Large.side k) η + F + 2 * ε' := by
    filter_upwards [h₁ t ht ht1 ε' hε', dvd_side hq] with k hk hd
    refine le_of_tendsto (hr.side (Large.side k) ht ht1) ?_
    filter_upwards [hk, h₂ (Large.side k) q η ε hq hd hη hη1 hε hε1 ε' hε'] with m hm hm'
    have he : C₂ / (ε^2 * (q * η)^2) = 426 * (C₂ / (426 * ε^2) * (1 / (q * η)^2)) := by
      field_simp
    rw [he] at hm'
    change _ ≤ stiffness β i j (Large.side m) (Large.side k) q + C₁ * t^δ + ε' at hm
    unfold F
    linarith only [hm, hm', hε']
  refine le_trans ?_ (add_le_add_right hF _)
  have h426 : 0 < (1 + ε) / 426 := by positivity
  refine le_of_forall_pos_le_add fun e he => ?_
  let ε' := e / (2 + (1 + ε) / 426)
  have hd : 0 < 2 + (1 + ε) / 426 := by positivity
  have hε' : 0 < ε' := div_pos he hd
  have hee : (2 + (1 + ε) / 426) * ε' = e := mul_div_cancel₀ _ hd.ne'
  have hup : ∀ᶠ k in atTop, rate β i j (Large.side k) η < bulkRate β i j η + ε' :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε') (hb.isBounded hη hη1)
  refine limsup_le_of_le (hb.isCobounded ht ht1) ?_
  filter_upwards [hstep ε' hε', hup] with k hk hk'
  have h8 := mul_le_mul_of_nonneg_left hk'.le h426.le
  change _ ≤ (1 + ε) / 426 * bulkRate β i j η + F + e
  rw [← hee]
  linarith only [hk, h8]

theorem tendsto_bulk (hr : HasRate β i j) (hf : FrequencyBound β i j) (hc : ChargeBound β i j) :
    Tendsto (fun s : ℝ => s * bulkRate β i j (Real.exp (-s))) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, C, h⟩ := bulk_step hb hr hf hc (a := 235/100000) (b := 2349/1000000)
    (ε := 1/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Iterate.tendsto_mul (ρ := (1 + 1/2000) / 426) (b := 2349/1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ
    (fun t => hb.bulk_nonneg) (fun t => hb.bulk_le) h

/-- Every large half-width has a section which is a multiple of its full width
and whose pressure increase is small compared to the reciprocal logarithm. -/
theorem exists_section (hr : HasRate β i j) (hf : FrequencyBound β i j) (hc : ChargeBound β i j)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop, ∃ (M : ℕ) (_ : NeZero M), 2 * L + 1 ∣ M ∧
      rate β i j M ((L : ℝ)^(-(1/4) : ℝ)) * Real.log L ≤ ε := by
  have hl : Tendsto (fun L : ℕ => Real.log (L : ℝ) / 4) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have ht := (tendsto_bulk hb hr hf hc).comp hl
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity)),
    eventually_ge_atTop 2] with L hL h2
  have h0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  let μ := (L : ℝ)^(-(1/4) : ℝ)
  have hμ : 0 < μ := Real.rpow_pos_of_pos h0 _
  have hμ1 : μ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have he : Real.exp (-(Real.log L / 4)) = μ := by
    unfold μ
    rw [Real.rpow_def_of_pos h0]
    congr 1
    ring
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  simp only [Function.comp_apply, he] at hL
  have hup : ∀ᶠ k in atTop, rate β i j (Large.side k) μ <
      bulkRate β i j μ + ε / (2 * Real.log L) :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (by positivity)) (hb.isBounded hμ hμ1)
  obtain ⟨k, hk, hd⟩ := (hup.and (dvd_side (show 0 < 2 * L + 1 by omega))).exists
  refine ⟨Large.side k, inferInstance, (Nat.dvd_mul_left _ 2).trans hd, ?_⟩
  have h9 := mul_le_mul_of_nonneg_right hk.le hlog.le
  have h10 : ε / (2 * Real.log L) * Real.log L = ε / 2 := by field_simp
  rw [add_mul, h10] at h9
  exact h9.trans (by linarith only [hL])

end Bulk

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large
end
