module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.High
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Induction on the exponent in the bound of the prediction errors. A bound with the exponent
`e` gives the exponent `1 / (3 - 2 * e)`, and these exponents increase to `1 / 2`. See
research/critical-state/work/moderate.md, section 三, item 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Domination (block block_full)
section Scale

variable {u e X R l : ℝ}

theorem scale_facts (hu : 0 < u) (hu1 : u ≤ 1) (he0 : 0 ≤ e) (he : e < 1 / 2)
    (hX : X = u ^ (1 / (3 - 2 * e))) (hR : 1 ≤ R) (hRX : R ≤ X⁻¹) (hl : l = (8 * R)⁻¹) :
    0 < X ∧ X ≤ 1 ∧ u ≤ X ∧ R ^ 2 * u ≤ 1 ∧ R ^ 2 * (u * (u + l ^ 2) ^ e) ≤ 2 * X := by
  have hq : 0 < 3 - 2 * e := by linarith
  have hX0 : 0 < X := hX ▸ Real.rpow_pos_of_pos hu _
  have hX1 : X ≤ 1 := hX ▸ Real.rpow_le_one hu.le hu1 (by positivity)
  have hXu : X ^ (3 - 2 * e) = u := by
    rw [hX, ← Real.rpow_mul hu.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  have hR0 : 0 < R := one_pos.trans_le hR
  have hRp {p : ℝ} (hp : 0 ≤ p) : R ^ p * X ^ p ≤ 1 := by
    rw [← Real.mul_rpow hR0.le hX0.le]
    refine Real.rpow_le_one (by positivity) ?_ hp
    have := mul_le_mul_of_nonneg_right hRX hX0.le
    rwa [inv_mul_cancel₀ hX0.ne'] at this
  have h1 : u ≤ X := by
    have h := Real.rpow_le_rpow_of_exponent_ge hX0 hX1 (by linarith : (1 : ℝ) ≤ 3 - 2 * e)
    rwa [hXu, Real.rpow_one] at h
  have h2 : R ^ 2 * u ≤ 1 := by
    have h3 : u ≤ X ^ (2 : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_ge hX0 hX1 (by linarith : (2 : ℝ) ≤ 3 - 2 * e)
      rwa [hXu] at h
    have h4 := hRp (p := 2) zero_le_two
    rw [Real.rpow_two] at h4
    exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg R)).trans h4
  refine ⟨hX0, hX1, h1, h2, ?_⟩
  have h5 : u + l ^ 2 ≤ 2 * (R ^ 2)⁻¹ := by
    have h6 : u ≤ (R ^ 2)⁻¹ := by
      rw [le_inv_comm₀ hu (by positivity)]
      rw [mul_comm] at h2
      exact (le_inv_mul_iff₀ hu).mpr h2 |>.trans_eq (mul_one _)
    have h7 : l ^ 2 ≤ (R ^ 2)⁻¹ := by
      rw [hl, inv_pow]
      exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg R])
    linarith
  have h8 : (u + l ^ 2) ^ e ≤ 2 * R ^ (-(2 * e)) := by
    refine (Real.rpow_le_rpow (by positivity) h5 he0).trans ?_
    rw [Real.mul_rpow zero_le_two (by positivity)]
    have h9 : ((R ^ 2)⁻¹) ^ e = R ^ (-(2 * e)) := by
      rw [← Real.rpow_two, ← Real.rpow_neg hR0.le, ← Real.rpow_mul hR0.le]
      ring_nf
    rw [h9]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR0.le _)
    have h10 := Real.rpow_le_rpow_of_exponent_le (one_le_two (α := ℝ)) (by linarith : e ≤ 1)
    rwa [Real.rpow_one] at h10
  have h11 : R ^ 2 * (u * R ^ (-(2 * e))) = X * (R ^ (2 - 2 * e) * X ^ (2 - 2 * e)) := by
    have h12 : u = X * X ^ (2 - 2 * e) := by
      have h := Real.rpow_add hX0 1 (2 - 2 * e)
      rw [Real.rpow_one, show 1 + (2 - 2 * e) = 3 - 2 * e by ring, hXu] at h
      exact h
    have h13 : R ^ (2 - 2 * e) = R ^ 2 * R ^ (-(2 * e)) := by
      rw [sub_eq_add_neg, Real.rpow_add hR0, Real.rpow_two]
    rw [h13]
    nth_rewrite 1 [h12]
    ring
  have h14 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 hu.le) (sq_nonneg R)
  have h15 := mul_le_mul_of_nonneg_left (hRp (p := 2 - 2 * e) (by linarith)) hX0.le
  rw [mul_one, ← h11] at h15
  linarith

end Scale

variable {N : ℕ+} {k : ℕ} {ν : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure ν]
  {S : Set (Spin N → ℝ)} {C r c₀ K δ e D : ℝ} {A : Type} [TopologicalSpace A] [CompactSpace A]
  [T2Space A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] {ρ : Measure A}
  [IsProbabilityMeasure ρ] {s : A → ℝ}

/-- A dyadic scale at which the block averages are close to the mean. -/
theorem Regular.exists_scale (hν : Regular ν S C r) (hC : 0 < C) (hr : 0 ≤ r) {X : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) : ∃ i : ℕ, (2:ℝ) ^ i ≤ X⁻¹ ∧ ∀ F ∈ S, ∀ x : DyadicTorus k,
      ∫ ω, (block (2 ^ i) (fun y => F (ω y)) x - ∫ ω, F (ω x) ∂ν) ^ 2 ∂ν ≤ 3872 * C * X + 2 * r := by
  by_cases h : (2:ℝ) ^ (k + 2) ≤ X⁻¹
  · refine ⟨k + 2, h, fun F hF x => ?_⟩
    simp only [block_full, hν.mean_site hC hF x]
    refine (hν.spatial F hF).trans ?_
    have : 0 ≤ 3872 * C * X := by positivity
    linarith
  · obtain ⟨i, h1, h2⟩ := exists_nat_pow_near ((one_le_inv₀ hX).mpr hX1) (one_lt_two (α := ℝ))
    have hi : i < k + 2 := by
      by_contra hn
      exact h ((pow_le_pow_right₀ one_le_two (not_lt.mp hn)).trans h1)
    refine ⟨i, h1, fun F hF x => (hν.low hC hF hi.le x).trans ?_⟩
    have h3 : 1 / (2:ℝ) ^ i ≤ 2 * X := by
      rw [div_le_iff₀ (by positivity)]
      have h4 := mul_lt_mul_of_pos_right h2 hX
      rw [inv_mul_cancel₀ hX.ne', pow_succ] at h4
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1936 * C)
    rw [mul_one_div] at h5
    linarith

/-- The bound of the prediction errors with the exponent `e`, for all sparse records. -/
def Level (ν : Measure (DyadicTorus k → Spin N)) (ρ : Measure A) (S : Set (Spin N → ℝ))
    (c₀ K δ r e D : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : ι → A → (DyadicTorus k → Spin N) → ℝ) (u : ℝ),
    Kernel ρ f → (∀ i a ω, c₀ ≤ f i a ω) → Sparse ν ρ S f K δ u → 0 < u → δ ≤ 2 * u →
      ∀ F ∈ S, ∑ x, gap ν ρ f Finset.univ (fun ω => F (ω x)) (∫ ω, F (ω x) ∂ν) ≤
        Fintype.card (DyadicTorus k) * (D * (u ^ e + r))

/-- The prediction error is always bounded. -/
theorem Regular.sum_gap_le (hν : Regular ν S C r) {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : ι → A → (DyadicTorus k → Spin N) → ℝ} (hf : Kernel ρ f) {F : Spin N → ℝ} (hF : F ∈ S) :
    ∑ x, gap ν ρ f Finset.univ (fun ω => F (ω x)) (∫ ω, F (ω x) ∂ν) ≤
      Fintype.card (DyadicTorus k) * 36 := by
  have h (x : DyadicTorus k) :
      gap ν ρ f Finset.univ (fun ω => F (ω x)) (∫ ω, F (ω x) ∂ν) ≤ 36 := by
    have hc := continuous_site (k := k) (hν.continuous F hF) x
    refine (hf.gap_le hc _).trans ?_
    have hm : |∫ ω, F (ω x) ∂ν| ≤ 3 := by
      refine abs_integral_le_integral_abs.trans ((integral_mono (integrable_continuous hc.abs)
        (integrable_const 3) fun ω => hν.bound F hF _).trans (by simp))
    have h1 := integral_mono (μ := ν) (integrable_continuous
      ((hc.sub (continuous_const (y := ∫ ω, F (ω x) ∂ν))).pow 2)) (integrable_const 36) fun ω => by
        have h2 := abs_le.mp (hν.bound F hF (ω x))
        have h3 := abs_le.mp hm
        have h4 : |F (ω x) - ∫ ω, F (ω x) ∂ν| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
        rw [sq_abs] at h5
        simpa using h5.trans (by norm_num)
    simpa using h1
  refine (Finset.sum_le_sum fun x _ => h x).trans_eq ?_
  simp

theorem level_zero (hν : Regular ν S C r) (hr : 0 ≤ r) : Level ν ρ S c₀ K δ r 0 36 := by
  intro ι _ _ f u hf _ _ _ _ F hF
  refine (hν.sum_gap_le hf hF).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [Real.rpow_zero]
  linarith

/-- One step of the induction on the exponent. -/
theorem Level.step (hν : Regular ν S C r) (hC : 0 < C) (hr : 0 ≤ r) (hs : Fair ρ s)
    (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1 / 2) (hK : 1 ≤ K) (hδ : 0 ≤ δ) (he0 : 0 ≤ e) (he : e < 1 / 2)
    (hD : 0 ≤ D) (h : Level ν ρ S c₀ K δ r e D) :
    Level ν ρ S c₀ K δ r (1 / (3 - 2 * e))
      (4 * (256 * (C + 4) * c₀⁻¹ * K) * (D + 1) + 7744 * C + 40) := by
  intro ι _ _ f u hf hlow hsp hu hδu F hF
  set L := 256 * (C + 4) * c₀⁻¹ * K with hL
  have hL0 : 0 ≤ L := by positivity
  have hq : 0 < 3 - 2 * e := by linarith
  set V : ℝ := (Fintype.card (DyadicTorus k) : ℝ)
  have hV : 0 ≤ V := Nat.cast_nonneg _
  rcases le_total 1 u with hu1 | hu1
  · refine (hν.sum_gap_le hf hF).trans (mul_le_mul_of_nonneg_left ?_ hV)
    have h1 : 1 ≤ u ^ (1 / (3 - 2 * e)) := Real.one_le_rpow hu1 (by positivity)
    have h2 : 36 ≤ 4 * L * (D + 1) + 7744 * C + 40 := by
      have : 0 ≤ 4 * L * (D + 1) := by positivity
      linarith
    nlinarith
  set X := u ^ (1 / (3 - 2 * e)) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hu _
  obtain ⟨i, hi, hlo⟩ := hν.exists_scale hC hr hX0 (Real.rpow_le_one hu.le hu1 (by positivity))
  set l : ℝ := (8 * ((2 ^ i : ℕ) : ℝ))⁻¹ with hl
  have hcast : ((2 ^ i : ℕ) : ℝ) = (2:ℝ) ^ i := by push_cast; rfl
  obtain ⟨-, hX1, huX, h1, h2⟩ := scale_facts (R := ((2 ^ i : ℕ) : ℝ)) (l := l) hu hu1 he0 he hX
    (hcast ▸ one_le_pow₀ one_le_two) (hcast ▸ hi) hl
  have hcF := hν.continuous F hF
  have hlF (t : Spin N) : |l * F t| ≤ 1 / 2 := by
    have h3 : (1:ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := hcast ▸ one_le_pow₀ one_le_two
    have h4 : l ≤ 8⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have h5 : 0 < l := inv_pos.mpr (by linarith)
    rw [abs_mul, abs_of_pos h5]
    have := mul_le_mul h4 (hν.bound F hF t) (abs_nonneg _) (by norm_num)
    linarith
  have hl2 := sq_nonneg l
  have hg := kernel_probe (T := DyadicTorus k) hs hcF hlF
  have h3 := high_le (K := K) (δ := δ) (u := u) (m := D * ((u + l ^ 2) ^ e + r)) (R := 2 ^ i)
    hν hC hs hf hc0 hc1 hlow hsp hF (by positivity) hl (by positivity)
    (h (ι ⊕ DyadicTorus k) (Sum.elim f (probe s l F)) (u + l ^ 2) (hf.sum hg)
      (fun i a ω => by
        cases i
        exacts [hlow _ a ω, hc1.trans (probe_ge hs hlF _ a ω)])
      (hsp.sum (sparse_probe hs hcF hF l hK hδ)) (by linarith) (by linarith))
  have h4 (x : DyadicTorus k) : gap ν ρ f Finset.univ (fun ω => F (ω x)) (∫ ω, F (ω x) ∂ν) ≤
      2 * gap ν ρ f Finset.univ (local_difference F (2 ^ i) x) 0 +
        2 * (3872 * C * X + 2 * r) := by
    have h5 := hf.gap_add_le (μ := ν) (J := Finset.univ) (continuous_difference hcF (2 ^ i) x)
      (continuous_block hcF (2 ^ i) x) 0 (∫ ω, F (ω x) ∂ν)
    have h6 := (hf.gap_le (μ := ν) (J := Finset.univ) (continuous_block hcF (2 ^ i) x)
      (∫ ω, F (ω x) ∂ν)).trans (hlo F hF x)
    simp only [local_difference, sub_add_cancel, zero_add] at h5 ⊢
    linarith
  refine (Finset.sum_le_sum fun x _ => h4 x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set R2 : ℝ := ((2 ^ i : ℕ) : ℝ) ^ 2
  have hR2 : 0 ≤ R2 := sq_nonneg _
  have h7 : R2 * (u * (D * ((u + l ^ 2) ^ e + r) + δ)) ≤ 2 * D * X + D * r + 2 * X := by
    have e1 := mul_le_mul_of_nonneg_left h2 hD
    have e2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hD hr)
    have e3 := mul_le_mul_of_nonneg_left h1 hδ
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg hL0 hV)
  have h9 : L * (R2 * (u * (V * (D * ((u + l ^ 2) ^ e + r) + δ)))) =
      L * V * (R2 * (u * (D * ((u + l ^ 2) ^ e + r) + δ))) := by ring
  rw [h9] at h3
  have h10 := h3.trans h8
  have h11 : 0 ≤ V * (r * (2 * L * D + 4 * L + 7744 * C + 36) + 40 * X) := by positivity
  change 2 * _ + V * _ ≤ _
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
