module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail.Scale
import Mathlib.Tactic

/-! A dyadic test with the ordinary block estimate or with the sharper
second harmonic block estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail

open MeasureTheory LeeYang PhaseDiagram Moderate Moderate.Record
open Domination (block)

variable {N : ℕ+} {k : ℕ} {ν : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure ν]
  {S : Set (Spin N → ℝ)} {C r δ p b m n l : ℝ} {A : Type} [TopologicalSpace A] [CompactSpace A]
  [T2Space A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] {ρ : Measure A}
  [IsProbabilityMeasure ρ] {s : A → ℝ} {F G : Spin N → ℝ} {R : ℕ} {ι : Type} [Fintype ι]
  [DecidableEq ι] {f : ι → A → (DyadicTorus k → Spin N) → ℝ}

local notation "T" => DyadicTorus k
local notation "Ω" => (DyadicTorus k → Spin N)
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

variable {u z α q d e γ L B D : ℝ}

theorem Scale.ordinary (a : Scale u z k) (hν : Regular ν S C r)
    (hC : 0 < C) (hG : G ∈ S) (hr : r ≤ u ^ z) (x : T) :
    (∫ ω, (Group.smooth G a.i x ω - ∫ η, G (η x) ∂ν)^2 ∂ν) ≤
      (3872 * C + 2) * u ^ z := by
  refine (hν.low hC hG a.fits x).trans ?_
  rw [← mul_one_div (1936 * C)]
  linarith only [hr, mul_le_mul_of_nonneg_left a.lower hC.le]

omit [IsProbabilityMeasure ν] in
theorem Scale.special (a : Scale u z k) (hu : 0 < u) (hu' : u ≤ 1)
    (hc : Group.Controls ν S F C r (u ^ α)) (hC : 0 < C)
    (h₁ : q ≤ 2*α + z) (h₂ : q ≤ 2*z) (x : T) :
    (∫ ω, (Group.smooth F a.i x ω - ∫ η, F (η x) ∂ν)^2 ∂ν) ≤
      (6 * C) * u ^ q := by
  refine (hc.sharp a.i a.fits x).trans ?_
  have h1 : (u ^ α)^2 / (2:ℝ)^a.i ≤ 2 * u ^ q := by
    rw [← mul_one_div]
    refine (mul_le_mul_of_nonneg_left a.lower (sq_nonneg _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (decrease hu hu' h₁) zero_le_two)
    rw [Real.rpow_add hu, mul_comm (2:ℝ) α, Real.rpow_mul hu.le, Real.rpow_two]
    exact le_of_eq (by ring)
  have h2 : 1 / ((2:ℝ)^a.i)^2 ≤ 4 * u ^ q := by
    have h := pow_le_pow_left₀ (by positivity) a.lower 2
    rw [div_pow, one_pow] at h
    refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (decrease hu hu' h₂) (by norm_num)))
    rw [mul_comm (2:ℝ) z, Real.rpow_mul hu.le, Real.rpow_two]
    exact le_of_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le).trans_eq (by ring)

theorem Pair.power (h : Pair ν ρ S F f δ p b)
    (hν : Regular ν (insert F S) C r) (hC : 0 < C) (hs : Fair ρ s)
    (hG : G ∈ insert F S) (a : Scale u z k) (hu : 0 < u) (hu' : u ≤ 1)
    (hL : ∀ x : T, (∫ ω, (Group.smooth G a.i x ω - ∫ η, G (η x) ∂ν)^2 ∂ν) ≤ L * u ^ q)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hd : δ ≤ u ^ d) (he : δ ≤ u ^ e)
    (hp : 0 ≤ p) (hp' : p ≤ 2 * u ^ α) (hb : 0 ≤ b) (hb' : b ≤ 2 * u ^ γ)
    (hx : q + 2*z ≤ α + d) (hy : q + 2*z ≤ γ + e)
    (hU : ∀ H ∈ S, gain ν ρ (Sum.elim f (probe s (strength a.i) G)) H ≤ V * (B * u ^ d))
    (hF : gain ν ρ (Sum.elim f (probe s (strength a.i) G)) F ≤ V * (D * u ^ e)) :
    gain ν ρ f G ≤ V * (cost C B D L * u ^ q) :=
  (h.step hν hC hs hG a.i hL (by positivity) (by positivity) hU hF).trans
    (mul_le_mul_of_nonneg_left (a.cost_le hu hu' hC hB hD hδ hd he hp hp' hb hb' hx hy L)
      (Nat.cast_nonneg _))

omit [IsProbabilityMeasure ν] [CompactSpace A] [T2Space A] [BorelSpace A]
  [SecondCountableTopology A] [IsProbabilityMeasure ρ] in
theorem Pair.coarse (h : Pair ν ρ S F f δ p b)
    (hl : Level ν ρ (insert F S) bottom toll δ r e D)
    (hu : 0 < u) (hu' : u ≤ 1) (hD : 0 ≤ D) (he : 0.495 ≤ e) (he' : e < 1/2)
    (hp : 0 < p+b) (hδ : δ ≤ 2*(p+b)) (hpb : p+b ≤ 4 * u ^ α)
    (ha : 0 ≤ α) (hd : d ≤ α * 0.495) (hr : r ≤ u ^ d) (hG : G ∈ insert F S) :
    gain ν ρ f G ≤ V * (5 * D * u ^ d) := by
  have h0 : 0 ≤ e := by linarith only [he]
  have h1 : (p+b) ^ e ≤ 4 * u ^ d := by
    refine (Real.rpow_le_rpow hp.le hpb h0).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hu.le]
    have h4 : (4:ℝ) ^ e ≤ 4 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 4) (show e ≤ 1 by linarith only [he'])
    exact mul_le_mul h4 (decrease hu hu' (hd.trans (mul_le_mul_of_nonneg_left he ha)))
      (by positivity) (by norm_num)
  exact (hl ι f (p+b) h.kernel h.floor h.sparse hp hδ G hG).trans
    (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (add_le_add h1 hr) hD).trans_eq (by ring)) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail
end
