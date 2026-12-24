module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Frame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The marked potential takes nearly the same values at the representatives of a
site and of a bond near it, continuity/variable.md (4), also with random weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Mark (Axes)
open Stiffness.Compact (Source bulk Moments Energy Moderate)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

/-- The volume times the energy density. -/
theorem volume_mul (l : ℕ) (hl : 1 ≤ l) (M : ℕ) (C : ℝ≥0∞) (R : ℕ) :
    C * R ≤ ((M + 1 : ℕ) * (l:ℝ≥0∞) ^ 3) * (C * (R / (l:ℝ≥0∞) ^ 3)) := by
  have h0 : (l:ℝ≥0∞) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hl))
  have h1 : (l:ℝ≥0∞) ^ 3 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top l)
  calc C * R = 1 * (C * ((l:ℝ≥0∞) ^ 3 * (R / (l:ℝ≥0∞) ^ 3))) := by
        rw [ENNReal.mul_div_cancel h0 h1, one_mul]
    _ ≤ (M + 1 : ℕ) * (C * ((l:ℝ≥0∞) ^ 3 * (R / (l:ℝ≥0∞) ^ 3))) :=
        mul_le_mul_left (by exact_mod_cast Nat.succ_pos M) _
    _ = _ := by ring

/-- continuity/variable.md (4) with weights which have all moments. -/
theorem exists_change (hβ : 0 < β) (hm : Moments β E ν) (he : Energy β E ν)
    (hs : Span.HasSpan β E ν n) (hr : Retain.HasRetainedSet β E ν t) (L₀ M : ℕ) (m' : ℕ → ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, 1 ≤ l →
      ∀ T : Site → SpinConfiguration N → ℝ, (∀ x, Moderate ν.toMeasure m' (T x)) →
        ∀ S : Finset Site, S.card ≤ M * l ^ 3 → ∀ a : Site → LatticeBond,
          (∀ x, a x ∈ Span.near x) →
            ∑ x ∈ S, ∫⁻ σ, ‖T x σ‖ₑ * ‖posted β E n R Q g (a x) σ - settled β E t R Q g x σ‖ₑ ^ (2:ℝ)
              ∂ν.toMeasure ≤ (l:ℝ≥0∞) ^ 3 * (C * (R / (l:ℝ≥0∞) ^ 3) ^ (63/100 : ℝ)) := by
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  obtain ⟨C₁, hC₁, h1⟩ := exists_energy hβ.le hm he L₀
  obtain ⟨K, hK⟩ := exists_posts hβ hs hr
  obtain ⟨b, B, hb⟩ := exists_nearby hr
  obtain ⟨C₂, hC₂, h2⟩ := hK.exists_replace hb m m'
  refine ⟨(M + 1 : ℕ) * (C₂ * C₁ ^ (63/100 : ℝ)), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top hC₂ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₁)),
    fun R hR Q g hg l hl T hT S hS a ha => ?_⟩
  have hc : (S.card : ℝ≥0∞) ≤ (M + 1 : ℕ) * (l:ℝ≥0∞) ^ 3 := by
    exact_mod_cast hS.trans (Nat.mul_le_mul_right _ (Nat.le_succ M))
  refine (h2 (fun x => bulk β E R Q g x) (hm' R hR Q g hg) T hT _ (C₁ * (R / (l:ℝ≥0∞) ^ 3))
    ((h1 R hR Q g hg).trans (volume_mul l hl M C₁ R)) S hc a ha).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  ring

/-- A bound in extended nonnegative numbers as a bound of real numbers. -/
theorem sum_integral_sq_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ S, MemLp (f i) 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ i ∈ S, ∫⁻ ω, ‖f i ω‖ₑ ^ (2:ℝ) ∂μ ≤ ENNReal.ofReal B) :
    ∑ i ∈ S, ∫ ω, f i ω ^ 2 ∂μ ≤ B := by
  rw [← ENNReal.ofReal_le_ofReal_iff hB]
  refine le_trans (le_of_eq ?_) h
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hf i hi).integrable_sq (.of_forall fun ω => sq_nonneg _)]
  refine lintegral_congr fun ω => ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    Real.rpow_two, sq_abs]

theorem card_box_le {l : ℕ} (hl : 1 ≤ l) : (box l).card ≤ 27 * l ^ 3 := by
  have h := Compact.box_card_le 1 hl
  rw [one_mul] at h
  have h1 : ((box l).card : ℝ) ≤ 27 * l ^ 3 := h.trans_eq (by norm_num)
  exact_mod_cast h1

theorem posted_moderate {m : ℕ → ℝ} {R : ℕ} {Q : Finset Site} {g : Site → ℝ} {K : ℝ≥0∞} {r : ℕ}
    {c : LatticeBond → SpinConfiguration N → ℝ} {D : Site → SpinConfiguration N → ℝ}
    (hK : Posts ν.toMeasure K r c D (Span.agent β E n) (seat β E t))
    (h : ∀ x, Moderate ν.toMeasure m (bulk β E R Q g x)) (e : LatticeBond) :
    Moderate ν.toMeasure (Compact.twice m) (posted β E n R Q g e) := hK.moderate h e

/-- continuity/variable.md (4). -/
theorem smallReplacements (hβ : 0 < β) (hm : Moments β E ν) (he : Energy β E ν)
    (hs : Span.HasSpan β E ν n) (hr : Retain.HasRetainedSet β E ν t) :
    SmallReplacements β E ν n t := by
  intro L₀
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  obtain ⟨K, hK⟩ := exists_posts hβ hs hr
  obtain ⟨b, B, hb⟩ := exists_nearby hr
  obtain ⟨C, hC, h⟩ := exists_change hβ hm he hs hr L₀ 27 fun _ => 1
  refine ⟨C.toReal, fun R hR Q g hg l hl z F hF a ha => ?_⟩
  have hl1 : 1 ≤ l := hR.trans hl
  have hl0 : (0:ℝ) < (l:ℝ) ^ 3 := by have : 0 < l := hl1; positivity
  have hT (x : Site) : Moderate ν.toMeasure (fun _ => 1) fun _ : SpinConfiguration N => (1:ℝ) :=
    ⟨aestronglyMeasurable_const, fun q => by simp, fun q => by simp⟩
  have h1 := h R hR Q g hg l hl1 (fun _ _ => 1) hT F
    ((Finset.card_le_card hF).trans ((Finset.card_map _).trans_le (card_box_le hl1))) a ha
  simp only [eNorm_one, one_mul] at h1
  refine sum_integral_sq_le F (fun x _ => ((posted_moderate hK (hm' R hR Q g hg) (a x)).sub
    (hb.moderate (hm' R hR Q g hg) x)).memLp_two) (by positivity) (h1.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_div_of_pos hl0, ENNReal.ofReal_pow (Nat.cast_nonneg l), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
