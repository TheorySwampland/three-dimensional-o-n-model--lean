module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Fiber
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Finiteness

/-! The spatial average of a random array at the representatives of the sites. The
heights at the representatives are bounded below, so the average is controlled by
the average of the array times the height, with a small loss in the power,
continuity/scalar-variance/shell.md (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Stiffness.Compact (Moderate Nearby)
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b B : ℝ} {π : Ω → Site → Site}

theorem thin_mono {c d : ℝ} (h : c ≤ d) (z : Site) : thin d z ≤ thin c z := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_))
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (norm_nonneg z) _)

theorem thin_le_one {c : ℝ} (hc : 0 ≤ c) (z : Site) : thin c z ≤ 1 := by
  rw [thin, ENNReal.ofReal_le_one]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg z) _)))

/-- Far displacements cost more than every power of the inverse distance. -/
theorem exists_far {c : ℝ} (hc : 0 < c) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (l : ℕ) (z : Site), 1 ≤ l →
    (l:ℝ) ≤ ‖z‖ → thin c z ≤ K * (l:ℝ≥0∞)⁻¹ ^ 4 := by
  obtain ⟨K, hK⟩ := exists_pow_mul_thin hc 4
  refine ⟨K, ENNReal.coe_ne_top, fun l z hl hz => ?_⟩
  have h0 : (l:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hl)
  have h1 : (l:ℝ≥0∞) ^ 4 ≤ ENNReal.ofReal (1 + ‖z‖) ^ 4 := by
    refine pow_le_pow_left' ?_ 4
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : (l:ℝ≥0∞) ^ 4 * thin c z ≤ K :=
    (mul_le_mul_left h1 _).trans ((hK z).trans (mul_le_of_le_one_right zero_le
      (thin_le_one (half_pos hc).le z)))
  rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero 4 h0))
    (.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top l))), mul_comm]
  exact h2

variable [IsProbabilityMeasure μ]

/-- shell.md (9) in the fourth moment. -/
theorem exists_mean (hπ : Nearby μ b B π) (m : ℕ → ℝ) {C₀ : ℝ≥0∞} (hC₀ : C₀ ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ Y : Site → Ω → ℝ, (∀ x, Moderate μ m (Y x)) → ∀ (l : ℕ) (N s : ℝ≥0∞),
      1 ≤ l → s ≤ 1 → (l:ℝ≥0∞)⁻¹ ≤ s → ∀ S P : Finset Site, S.card ≤ N →
        (∀ x ∈ S, ∀ z : Site, ‖z‖ ≤ l → x + z ∈ P) →
          ∫⁻ ω, (∑ x ∈ P, ‖Y x ω‖ₑ) ^ (4:ℝ) ∂μ ≤ N ^ (4:ℝ) * (C₀ * s ^ (4:ℝ)) →
            ∫⁻ ω, (∑ x ∈ S, ‖Y (π ω x) ω‖ₑ) ^ (4:ℝ) ∂μ ≤ N ^ (4:ℝ) * (C * s ^ (18/5 : ℝ)) := by
  have hb := hπ.rate
  obtain ⟨K, hK, hfar⟩ := exists_far (c := b / 4) (by linarith)
  let C₄ : ℝ≥0∞ := ENNReal.ofReal √B * ENNReal.ofReal (1 + m ⌈(8:ℝ)⌉₊) ^ (1/2 : ℝ)
  have hC₄ : C₄ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  let C₅ : ℝ≥0∞ := C₀ ^ (9/10 : ℝ) * C₄ ^ (1/10 : ℝ) + C₄ * K
  have hC₅ : C₅ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₀)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₄), ENNReal.mul_ne_top hC₄ hK⟩
  refine ⟨C₅ * (∑' z, thin (b / 80) z) ^ (4:ℝ), ENNReal.mul_ne_top hC₅
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (tsum_thin_lt_top (by linarith)).ne),
    fun Y hY l N s hl hs hs' S P hS hP hA => ?_⟩
  let A (x z : Site) : Set Ω := {ω | π ω x = x + z}
  have hYm (x : Site) : AEMeasurable (fun ω => ‖Y x ω‖ₑ) μ := (hY x).measurable.aemeasurable.eNorm
  let G (z : Site) (ω : Ω) : ℝ≥0∞ := ∑ x ∈ S, (A x z).indicator (fun ω => ‖Y (x + z) ω‖ₑ) ω
  have hi (x z : Site) : AEMeasurable ((A x z).indicator fun ω => ‖Y (x + z) ω‖ₑ) μ :=
    (hYm _).indicator (hπ.measurable x _)
  have hG (z : Site) : AEMeasurable (G z) μ := Finset.aemeasurable_fun_sum _ fun x _ => hi x z
  -- all displacements
  have h1 (z : Site) : ∫⁻ ω, G z ω ^ (4:ℝ) ∂μ ≤ N ^ (4:ℝ) * (C₄ * thin (b / 2) z) := by
    have h2 (x : Site) : ∫⁻ ω, (A x z).indicator (fun ω => ‖Y (x + z) ω‖ₑ) ω ^ (4:ℝ) ∂μ ≤
        C₄ * thin (b / 2) z := by
      have h3 := lintegral_shift_le hπ x z (f := fun ω => ‖Y (x + z) ω‖ₑ ^ (4:ℝ))
        ((hYm _).pow_const _) (K := ENNReal.ofReal (1 + m ⌈(8:ℝ)⌉₊)) (by
          have he : (4 * 2 : ℝ) = 8 := by norm_num
          simp only [← ENNReal.rpow_mul, he]
          exact lintegral_rpow_le (hY (x + z)) (q := 8) (by norm_num))
      refine (le_of_eq (lintegral_congr fun ω => ?_)).trans h3
      by_cases hω : ω ∈ A x z
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω,
          ENNReal.zero_rpow_of_pos (by norm_num)]
    have h4 : ∫⁻ ω, G z ω ^ (4:ℝ) ∂μ ≤ (S.card : ℝ≥0∞) ^ (3:ℝ) *
        ∑ x ∈ S, ∫⁻ ω, (A x z).indicator (fun ω => ‖Y (x + z) ω‖ₑ) ω ^ (4:ℝ) ∂μ := by
      rw [← lintegral_finsetSum' _ fun x _ => (hi x z).pow_const _, ← lintegral_const_mul'' _
        (Finset.aemeasurable_fun_sum _ fun x _ => (hi x z).pow_const _)]
      refine lintegral_mono fun ω => ?_
      have := ENNReal.rpow_sum_le_const_mul_sum_rpow S
        (fun x => (A x z).indicator (fun ω => ‖Y (x + z) ω‖ₑ) ω) (by norm_num : (1:ℝ) ≤ 4)
      norm_num only at this
      exact this
    refine h4.trans ((mul_le_mul_right (Finset.sum_le_sum fun x _ => h2 x) _).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    calc _ ≤ N ^ (3:ℝ) * N := mul_le_mul' (ENNReal.rpow_le_rpow hS (by norm_num)) hS
      _ = N ^ (3:ℝ) * N ^ (1:ℝ) := by rw [ENNReal.rpow_one]
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
  have h5 (z : Site) : thin (b / 20) z = thin (b / 80) z ^ (4:ℝ) := by
    rw [thin_rpow _ _ (by norm_num)]
    congr 1
    ring
  have h6 (z : Site) : ∫⁻ ω, G z ω ^ (4:ℝ) ∂μ ≤
      N ^ (4:ℝ) * (C₅ * s ^ (18/5 : ℝ)) * thin (b / 80) z ^ (4:ℝ) := by
    rw [← h5]
    rcases le_total ‖z‖ l with hz | hz
    · have h7 (ω : Ω) : G z ω ≤ ∑ x ∈ P, ‖Y x ω‖ₑ := by
        refine (Finset.sum_le_sum fun x _ => Set.indicator_le_self _ _ ω).trans ?_
        have h8 := Finset.sum_map S (addRightEmbedding z) fun x => ‖Y x ω‖ₑ
        refine (le_of_eq h8.symm).trans (Finset.sum_le_sum_of_subset fun y hy => ?_)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact hP x hx z hz
      have h9 (ω : Ω) : G z ω ^ (4:ℝ) ≤ ((∑ x ∈ P, ‖Y x ω‖ₑ) ^ (4:ℝ)) ^ (9/10 : ℝ) *
          (G z ω ^ (4:ℝ)) ^ (1/10 : ℝ) := by
        calc G z ω ^ (4:ℝ) = (G z ω ^ (4:ℝ)) ^ (9/10 : ℝ) * (G z ω ^ (4:ℝ)) ^ (1/10 : ℝ) := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
              norm_num
          _ ≤ _ := mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow (h7 ω)
              (by norm_num)) (by norm_num)) _
      refine (lintegral_mono h9).trans ((ENNReal.lintegral_mul_norm_pow_le
        ((Finset.aemeasurable_fun_sum _ fun x _ => hYm x).pow_const _) ((hG z).pow_const _)
          (by norm_num) (by norm_num) (by norm_num)).trans ?_)
      refine (mul_le_mul' (ENNReal.rpow_le_rpow hA (by norm_num))
        (ENNReal.rpow_le_rpow (h1 z) (by norm_num))).trans ?_
      rw [split_volume (by norm_num) (by norm_num) (by norm_num),
        mul_assoc (N ^ (4:ℝ)) (C₅ * s ^ (18/5 : ℝ))]
      refine mul_le_mul_right ?_ _
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.rpow_mul, thin_rpow _ _ (by norm_num)]
      have e1 : (4 * (9/10) : ℝ) = 18/5 := by norm_num
      have e2 : 1/10 * (b / 2) = b / 20 := by ring
      rw [e1, e2]
      calc _ = C₀ ^ (9/10 : ℝ) * C₄ ^ (1/10 : ℝ) * s ^ (18/5 : ℝ) * thin (b / 20) z := by ring
        _ ≤ _ := mul_le_mul_left (mul_le_mul_left le_self_add _) _
    · refine (h1 z).trans ?_
      rw [mul_assoc (N ^ (4:ℝ)) (C₅ * s ^ (18/5 : ℝ))]
      refine mul_le_mul_right ?_ _
      have h7 : thin (b / 2) z ≤ K * s ^ (18/5 : ℝ) * thin (b / 20) z := by
        have h8 : thin (b / 2) z = thin (b / 4) z * thin (b / 4) z := by
          rw [thin_mul]
          congr 1
          ring
        rw [h8]
        refine mul_le_mul' ((hfar l z hl hz).trans (mul_le_mul_right ?_ _))
          (thin_mono (by linarith) z)
        calc (l:ℝ≥0∞)⁻¹ ^ 4 ≤ s ^ 4 := pow_le_pow_left' hs' 4
          _ = s ^ (4:ℝ) := by norm_cast
          _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_ge hs (by norm_num)
      calc C₄ * thin (b / 2) z ≤ C₄ * (K * s ^ (18/5 : ℝ) * thin (b / 20) z) :=
            mul_le_mul_right h7 _
        _ = C₄ * K * s ^ (18/5 : ℝ) * thin (b / 20) z := by ring
        _ ≤ _ := mul_le_mul_left (mul_le_mul_left le_add_self _) _
  have h7 (ω : Ω) : ∑ x ∈ S, ‖Y (π ω x) ω‖ₑ = ∑' z, G z ω := by
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [tsum_eq_single (π ω x - x) fun z hz => ?_, Set.indicator_of_mem (by simp [A])]
    · rw [add_sub_cancel]
    · refine Set.indicator_of_notMem (fun hω => hz ?_) _
      rw [show π ω x = x + z from hω, add_sub_cancel_left]
  simp only [h7]
  refine (lintegral_tsum_rpow hG (by norm_num) (fun z => thin_ne_zero _ z) (fun z => thin_ne_top _ z)
    h6).trans (le_of_eq ?_)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
