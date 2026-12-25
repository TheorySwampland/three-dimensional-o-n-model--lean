module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Shift
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Exponent
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Cost
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Visit
import Mathlib.Analysis.Convex.Mul

/-! Sparse records predict a lattice coordinate only weakly. The read sets have to be known
from what they have read, and their level sets have to be measurable. See
research/critical-state/work/moderate.md, section 三, items 1 to 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Filter
variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b) {β s h p : ℝ} {k : ℕ}
  {G : (DyadicTorus k → Spin N) → ℝ}

theorem coin_nonneg {T : Type} [Fintype T] (hp : 0 ≤ p) (hp1 : p ≤ 1) (ω : T → Bool) :
    0 ≤ coin p ω := Finset.prod_nonneg fun t _ => by split_ifs <;> linarith

theorem natCast_le_card (k : ℕ) : (k : ℝ) ≤ Fintype.card (DyadicTorus k) := by
  have h1 : k ≤ Fintype.card (DyadicTorus k) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h3 : 2 ^ k ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right two_pos (by omega)
    exact h2.le.trans (h3.trans (Nat.le_self_pow three_ne_zero _))
  exact_mod_cast h1

/-- The variance of the spatial mean vanishes in the limit of large tori. -/
theorem eventually_ripple (N : ℕ+) {h₀ ε B : ℝ} (h0 : 0 < h₀) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ h, h₀ ≤ h → B * ripple N k h ≤ ε := by
  have hf := Compare.floor_pos N
  set c := (3 * Real.exp 1 ^ 2) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (B * c / (Compare.floor N * h₀ * ε))
  filter_upwards [eventually_ge_atTop (max n 1)] with k hk h hh
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_right n 1).trans hk
  have hk2 : (n : ℝ) ≤ k := by exact_mod_cast (le_max_left n 1).trans hk
  have h1 := hn.trans (hk2.trans (natCast_le_card k))
  rw [div_le_iff₀ (by positivity)] at h1
  have hV : (0 : ℝ) < Fintype.card (DyadicTorus k) :=
    (one_pos.trans_le hk1).trans_le (natCast_le_card k)
  have hh0 : 0 < h := h0.trans_le hh
  rw [ripple, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ ε * (Compare.floor N * Fintype.card (DyadicTorus k)))
  linarith

/-- The mean square of the prediction over the coins is a mean square distance. -/
theorem sum_coin_sq (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hG : Continuous G) :
    ∑ ω, coin p ω * mean (dyadicAction β a b k s h) (fun τ => look hab (dyadicAction β a b k s h)
      (fun σ => G (lower σ)) (chosen ω) τ ^ 2) =
        gap (lattice β a b k s h) (outcomeLaw a b p) (reading hab s h) Finset.univ G 0 := by
  refine (sum_coin_eq (φ := fun t => t ^ 2) hab hs hs1 hh hh1 hp hp1 hG (continuous_pow 2)).trans ?_
  simp only [gap, sub_zero]

/-- The mean square distance is the same at every site. -/
theorem card_mul_gap (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hG : Continuous G) (c : ℝ) (x : DyadicTorus k) :
    Fintype.card (DyadicTorus k) * gap (lattice β a b k s h) (outcomeLaw a b p) (reading hab s h)
      Finset.univ (fun ω => G (slide x ω)) c =
        ∑ y, gap (lattice β a b k s h) (outcomeLaw a b p) (reading hab s h) Finset.univ
          (fun ω => G (slide y ω)) c := by
  have h1 (y : DyadicTorus k) : gap (lattice β a b k s h) (outcomeLaw a b p) (reading hab s h)
      Finset.univ (fun ω => G (slide y ω)) c = gap (lattice β a b k s h) (outcomeLaw a b p)
        (reading hab s h) Finset.univ G c :=
    integral_post_slide (φ := fun t => (t - c) ^ 2) hab hs hs1 hh hh1 hp hp1 hG
      ((continuous_id.sub continuous_const).pow 2) y
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Fewer readings predict less, also when the read set depends on the readings. -/
theorem sum_coin_observed_le {φ : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ φ) (hφ : Continuous φ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hG : Continuous G)
    {R : (DyadicTorus k → Bool) → _ → Finset (Vertex (DyadicTorus k))} (hR : Moderate.Reads a b R) :
    ∑ ω, coin p ω * mean (dyadicAction β a b k s h) (fun τ => φ (look hab (dyadicAction β a b k s h)
      (fun σ => G (lower σ)) (R ω τ) τ)) ≤
        ∑ ω, coin p ω * mean (dyadicAction β a b k s h) (fun τ =>
          φ (look hab (dyadicAction β a b k s h) (fun σ => G (lower σ)) (chosen ω) τ)) :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (mean_adapted_convex_mono hab (continuous_dyadicAction β a b k s h)
      (hG.comp continuous_lower) hc hφ (hR ω).1 (hR ω).2.1 (hR ω).2.2) (coin_nonneg hp hp1 ω)

/-- Sparse records predict a mean-zero lattice coordinate only weakly. -/
theorem prediction_le (hβ : 0 < β) : PredictionBound hab β := by
  intro e _ he
  obtain ⟨C, hC, hreg⟩ := exists_regular hab hβ
  obtain ⟨D, hD, hD'⟩ := exists_uniform (N := N) (A := Outcome a b) hC (Real.exp_pos (-6))
    bottom_le one_le_toll he
  refine ⟨D + 1, by linarith, fun h₀ ε h0 hε => ?_⟩
  filter_upwards [eventually_ripple N h0 hε (B := D)] with k hk h hh s hs p hp hp2 hhp hsp R hR x c hc
  have hh0 : 0 < h := h0.trans_le hh.1
  have hp1 : p ≤ 1 := by linarith
  have := outcome_probability (a := a) (b := b) hp.le hp1
  have hν := hreg k s h hs.1 hs.2 hh0 hh.2
  have hf := kernel_reading (T := DyadicTorus k) hab hs.1 hs.2 hh0.le hh.2 hp.le hp1
  have hr := ripple_nonneg (N := N) (k := k) hh0.le
  have hcc := Anisotropy.continuous_value (N := N) c
  have hδ : (h + s) ^ 2 ≤ 2 * p := by
    have h1 := pow_le_pow_left₀ (add_nonneg hh0.le hs.1) (add_le_add hhp hsp) 2
    nlinarith
  have h1 := sum_coin_observed_le (β := β) (s := s) (h := h) (φ := fun t => t ^ 2) hab
    even_two.convexOn_pow (continuous_pow 2) hp.le hp1 (continuous_site hcc x) hR
  refine h1.trans ?_
  rw [sum_coin_sq hab hs.1 hs.2 hh0.le hh.2 hp.le hp1 (continuous_site hcc x)]
  have hm (y : DyadicTorus k) : ∫ ω, (ω y).val c ∂lattice β a b k s h = 0 :=
    (integral_lattice (continuous_site hcc y)).trans
      (Compare.mean_pendant_zero (dyadicProjection k) b hc (.inl y))
  have h2 := hD' k (lattice β a b k s h) (readings hab) (outcomeLaw a b p) sign (ripple N k h)
    ((h + s) ^ 2) hr (sq_nonneg _) hν (fair_sign hp.le hp1) (DyadicTorus k) (reading hab s h) p hf
      (bottom_le_reading hab hs.1 hs.2 hh0.le hh.2)
        (sparse_reading hab hs.1 hs.2 hh0.le hh.2 hp.le hp1) hp hp1 hδ _ (coordinate_mem hab c)
  have h3 := card_mul_gap (β := β) (k := k) hab hs.1 hs.2 hh0.le hh.2 hp.le hp1
    (continuous_site hcc 0) 0 x
  simp only [slide, zero_add] at h3
  simp only [hm, ← h3] at h2
  have hV : (0 : ℝ) < Fintype.card (DyadicTorus k) := Nat.cast_pos.mpr Fintype.card_pos
  have h4 := le_of_mul_le_mul_left h2 hV
  have h5 := hk h hh.1
  have h6 := Real.rpow_nonneg hp.le e
  refine h4.trans ?_
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
