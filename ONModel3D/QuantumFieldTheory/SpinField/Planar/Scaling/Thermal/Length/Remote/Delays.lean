module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Annulus

/-! A separate loss constant for each separation of the two
inner records. The delay is fixed before the interval length and
does not depend on an upper bound for the record separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Filter Critical StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)
open Weak (Peak quotient level)
open Weak.Choose (width)
open Weak.Lower (portion portion_pos)

variable {c ξ : ℝ} {l L B D M : ℕ}

theorem gaps_after {C : ℝ} (hC : 1 ≤ C)
    (hv : ∀ A ≥ (0:ℝ), ∃ K ≥ A, ∃ (β : Band) (i : ℕ),
      A < quotient β (2^i) ∧ Violation β K C l i)
    (hc : 0 < c) (hξ : 0 < ξ) (H : ℕ → ℝ) (hH : ∀ k, 0 < H k)
    (hu : ξ * (127:ℝ)^3 ≤ portion B/8) (hcov : Cover D) (hD : 1 ≤ D) (hl : D+3 ≤ l)
    (hL : 6 ≤ L) (hl' : l < L) (a : Scale L B M)
    (he : ∀ β : Band, ∀ t : ℕ, 1 ≤ t →
      12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2)
    (hy : ∀ β ∈ Set.Ioc 0 betaChi, ∀ i : ℕ, Peak β i → ∀ t : ℕ, 1 ≤ t → M*t ≤ 2^i →
      2 * ((L:ℝ)+3)^2 * slidingConstant * X β t ≤ portion B/8 * X β (2^i)) :
    ∃ d : ℕ → ℕ, ∀ T ≥ (0:ℝ), ∀ b : ℕ, ∃ K ≥ T, ∃ (β : Band) (n : ℕ),
      b ≤ n ∧ T < quotient β (2^n) ∧ Violation β K C l n ∧
      ∃ᶠ N in atTop, ¬ Uniform (in_band β.property).1.le K N l (2^n) ∧
        (∀ j < n, Uniform (in_band β.property).1.le (C*K) N l (2^j)) ∧
        ∀ k ≤ b, ∀ j, j+d k ≤ n → n ≤ j+b → Inner β c (2^j) →
          ¬ PairLabel β ξ (H k) N (2^n) (2^j) l L B := by
  have hB := portion_pos (show 1 ≤ B from (by decide : 1 ≤ 6).trans a.six)
  choose d hd he' using fun k => delay hB (factor c) ξ (H k) C L (max M (width L))
  refine ⟨d,fun T hT b => ?_⟩
  choose R hRp hR using fun k => he' k b
  have hsmall : ∀ᶠ Y in atTop, ∀ k ≤ b, R k ≤ Y :=
    (eventually_all_finite (Set.finite_Iic b)).mpr fun k _ => eventually_ge_atTop (R k)
  obtain ⟨Y,hY,hb,hk⟩ := ((eventually_ge_atTop T).and
    ((eventually_ge_atTop (X betaChi (2^b))).and hsmall)).exists
  obtain ⟨K,hK,β,n,hq,h⟩ := hv Y (hT.trans hY)
  have h₀ := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (large_radius β (2^b) n (hb.trans_lt hq))
  refine ⟨K,hY.trans hK,β,n,h₀,hY.trans_lt hq,h,h.frequent.mono ?_⟩
  rintro N ⟨hf,hprev⟩
  refine ⟨hf,hprev,fun k hm j hj hij hinner hlabel => hf ?_⟩
  have hK' := hT.trans (hY.trans hK)
  have ht : 1 ≤ 2^j := one_le_pow₀ one_le_two
  have hk₀ := hd k
  have hk₁ : 0 < d k := by
    by_contra! hh
    rw [show d k = 0 by omega,pow_zero] at hk₀
    have hu₀ := a.six.trans a.room
    omega
  have hs : 2^(d k) * 2^j ≤ (2:ℕ)^n := by
    rw [mul_comm,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hj
  have hmt := (Nat.mul_le_mul_right (2^j) ((le_max_left ..).trans hk₀)).trans hs
  have hwt := (Nat.mul_le_mul_right (2^j) ((le_max_right ..).trans hk₀)).trans hs
  exact ((hprev j (by omega)).jump a hcov hD hl hL hl' ht hmt hwt h.peak hinner hc
    (he β _ ht) (hH k) (mul_nonneg (zero_le_one.trans hC) hK') hξ hu
    (hy β (in_band β.property) n h.peak _ ht hmt) hlabel).mono
      (hR k K ((hk k hm).trans hK) n j hj hij)

theorem gaps_of_delays (hn : ¬ ∃ K R : ℝ, 0 < K ∧ 0 ≤ R ∧ Peaks K R l)
    (hc : 0 < c) (hξ : 0 < ξ) (H : ℕ → ℝ) (hH : ∀ k, 0 < H k)
    (hu : ξ * (127:ℝ)^3 ≤ portion B/8) (hcov : Cover D) (hD : 1 ≤ D) (hl : D+3 ≤ l)
    (hL : 6 ≤ L) (hl' : l < L) (a : Scale L B M)
    (he : ∀ β : Band, ∀ t : ℕ, 1 ≤ t →
      12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2)
    (hy : ∀ β ∈ Set.Ioc 0 betaChi, ∀ i : ℕ, Peak β i → ∀ t : ℕ, 1 ≤ t → M*t ≤ 2^i →
      2 * ((L:ℝ)+3)^2 * slidingConstant * X β t ≤ portion B/8 * X β (2^i)) :
    ∃ C ≥ (1:ℝ), ∃ d : ℕ → ℕ, ∀ T ≥ (0:ℝ), ∀ b : ℕ, ∃ K ≥ T, ∃ (β : Band) (n : ℕ),
      b ≤ n ∧ T < quotient β (2^n) ∧ Violation β K C l n ∧
      ∃ᶠ N in atTop, ¬ Uniform (in_band β.property).1.le K N l (2^n) ∧
        (∀ j < n, Uniform (in_band β.property).1.le (C*K) N l (2^j)) ∧
        ∀ k ≤ b, ∀ j, j+d k ≤ n → n ≤ j+b → Inner β c (2^j) →
          ¬ PairLabel β ξ (H k) N (2^n) (2^j) l L B := by
  obtain ⟨C,hC,hv⟩ := violations (by omega : 4 ≤ l) hn
  exact ⟨C,hC,gaps_after hC hv hc hξ H hH hu hcov hD hl hL hl' a he hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
