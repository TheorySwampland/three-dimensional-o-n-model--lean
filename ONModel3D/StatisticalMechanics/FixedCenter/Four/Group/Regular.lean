module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Group.Lattice
import Mathlib.Tactic

/-! Adding one second harmonic to the family of ordinary probes. Its
edge domination and block estimate are uniform in the torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Group

open MeasureTheory LeeYang PhaseDiagram Moderate
open Five.Harmonic (second continuous_second)
open scoped InnerProductSpace

variable {N : ℕ+} {a b : Fin N} {β s h u α : ℝ} {k : ℕ}
open Record (lattice Regular readings continuous_site continuous_dyadicAction integral_lattice
  integrable_continuous)
open Filter

local notation "T" => DyadicTorus k

/-- Uniform regularity and the sharper estimate for one distinguished probe. -/
structure Controls (μ : Measure (T → Spin N)) (S : Set (Spin N → ℝ))
    (F : Spin N → ℝ) (C r m : ℝ) : Prop where
  regular : Regular μ (insert F S) C r
  sharp : ∀ i ≤ k + 2, ∀ x : T,
    (∫ ω, (smooth F i x ω - ∫ η, F (η x) ∂μ)^2 ∂μ) ≤
      C * (m^2 / (2:ℝ)^i + 1 / ((2:ℝ)^i)^2)

theorem spatial_mean {F : Spin N → ℝ} (hf : Continuous F) (x : T) :
    (∫ ω, (Fintype.card T : ℝ)⁻¹ * ∑ y, F (ω y) ∂lattice β a b k s h) =
      ∫ ω, F (ω x) ∂lattice β a b k s h := by
  rw [integral_const_mul, integral_finsetSum _ (fun y _ => integrable_continuous (continuous_site hf y))]
  simp only [same_site hf _ x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

theorem regular_insert (hab : a ≠ b) {C D r r' : ℝ}
    (hreg : Regular (lattice β a b k s h) (readings hab) C r)
    (hd : Dominated β (second a b) D) (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : r ≤ r')
    (hF : let μ := lattice β a b k s h
          let F := second a b
          (∫ ω, (smooth F (k + 2) 0 ω - ∫ η, F (η 0) ∂μ)^2 ∂μ) ≤ r') :
    Regular (lattice β a b k s h) (insert (second a b) (readings hab)) (C + D) r' := by
  constructor
  · rintro F (rfl | hF)
    · exact continuous_second a b
    exact hreg.continuous _ hF
  · rintro F (rfl | hF) t
    · exact (abs_second_le _ _ t).trans (by norm_num)
    exact hreg.bound _ hF _
  · rintro F (rfl | hF) g
    · have hc := continuous_second a b
      have hG : Continuous fun ω : T → Spin N => Real.exp (∑ e, g e *
          (second a b (ω e.1) - second a b (ω (Large.target (dyadicProjection k) e)))) :=
        (continuous_finsetSum _ fun e _ =>
          ((continuous_site hc _).sub (continuous_site hc _)).const_mul _).rexp
      exact (integral_lattice hG).trans_le
        (Domination.mean_exp_edge_le a b k s h hc
          (Domination.dominated_mono hd (le_add_of_nonneg_left hC)) g)
    exact (hreg.edge _ hF g).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (Finset.sum_nonneg fun _ _ =>
        sq_nonneg _)))
  · rintro F (rfl | hf)
    · simpa only [smooth, Domination.block_full,
        ← spatial_mean (continuous_second a b) (0 : T)] using hF
    exact (hreg.spatial _ hf).trans hr

theorem small_ripple {N : ℕ+} {h₀ : ℝ} (hp : 0 < h₀) :
    ∀ᶠ k in atTop, ∀ h, h₀ ≤ h → Record.ripple N k h ≤ 1 / (2:ℝ)^(k+2) := by
  let A := (3 * Real.exp 1 ^ 2) ^ 2
  have hf := Compare.floor_pos N
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually (eventually_ge_atTop (A / (Compare.floor N * h₀)))]
    with k hk h hh
  have hhk : A ≤ (2:ℝ)^k * (Compare.floor N * h₀) :=
    (div_le_iff₀ (by positivity)).mp hk
  have hn : (Fintype.card (DyadicTorus k) : ℝ) = ((2:ℝ)^(k+2))^3 := by
    simp [ZMod.card]
  have hh' : 0 < h := hp.trans_le hh
  rw [Record.ripple, hn, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  change A * (2:ℝ)^(k + 2) ≤ _
  refine (mul_le_mul_of_nonneg_right hhk (by positivity)).trans ?_
  rw [mul_comm ((2:ℝ)^k), mul_assoc, ← pow_add, ← pow_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hh hf.le)
    (pow_le_pow_right₀ one_le_two (by omega)) (by positivity) (by positivity)

theorem full_cost {C : ℝ} (hC : 0 ≤ C) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ 1) (k : ℕ) :
    C * (m ^ 2 / (2:ℝ)^(k+2) + 1 / ((2:ℝ)^(k+2)) ^ 2) ≤
      2 * C / (2:ℝ)^(k+2) := by
  have hl := one_le_pow₀ (one_le_two (α := ℝ)) (n := k+2)
  have h1 := div_le_div_of_nonneg_right (show m ^ 2 ≤ 1 by nlinarith only [h0, hm]) (by positivity :
    0 ≤ (2:ℝ)^(k+2))
  have h2 := one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hl (by decide : (2 : ℕ) ≠ 0))
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC).trans_eq (by ring)

theorem exists_controls (hab : a ≠ b) (hβ : 0 < β) {A : ℝ}
    (hA : 0 < A) (hcmp : Comparison β a b A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u ε : ℝ}, 0 < u → u ≤ 1/8 → 0 < ε →
      ∀ᶠ k in atTop, ∀ {s h : ℝ}, Pressure.Window β a b k u s h →
        ∀ {α : ℝ}, α ∈ Set.Icc (1.72:ℝ) 2 → level β a b k s h ≤ 2 * u ^ α →
          Controls (lattice β a b k s h) (readings hab) (second a b) C ε (u ^ α) := by
  obtain ⟨B, hB, hreg⟩ := Record.exists_regular hab hβ
  obtain ⟨D, hD, hdom⟩ := dominated_second hβ a b
  have hl := lowCost_nonneg (N := N) hA.le hB.le
  let L := lowCost N A B
  refine ⟨B + (D + L), by unfold L; positivity, ?_⟩
  intro u ε hu hu' hε
  filter_upwards [small_ripple (N := N) (pow_pos hu 375),
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop ((2 * L + 1) / ε))]
    with k hr hk s h w α hα hm
  have hv : (2 * L + 1) / (2:ℝ)^(k+2) ≤ ε := by
    rw [div_le_iff₀ (by positivity), mul_comm ε]
    exact (div_le_iff₀ hε).mp ((show (2 * L + 1) / ε ≤ (2:ℝ)^k from hk).trans
      (pow_le_pow_right₀ one_le_two (show k ≤ k+2 by omega)))
  have hh := hreg k s h w.plane w.sle w.hpos w.upper
  have hr' := hr h w.field
  have hs (i : ℕ) (hi : i ≤ k+2) (x : DyadicTorus k) := low_second hab hβ hA hB
    hcmp w hu' hα.2 hm hh hi (hr'.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ one_le_two hi))) x
  have hL : 0 ≤ L := hl
  constructor
  · refine regular_insert hab hh (Domination.dominated_mono hdom (le_add_of_nonneg_right hL))
      hB.le (add_nonneg hD.le hL) (hr'.trans (le_trans ?_ hv)) ?_
    · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    · refine (hs (k+2) le_rfl 0).trans ((full_cost hL (Real.rpow_nonneg hu.le α)
        (Real.rpow_le_one hu.le w.small (by linarith only [hα.1])) k).trans (le_trans ?_ hv))
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  · intro i hi x
    exact (hs i hi x).trans (mul_le_mul_of_nonneg_right (by linarith only [hB, hD])
      (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Group
end
