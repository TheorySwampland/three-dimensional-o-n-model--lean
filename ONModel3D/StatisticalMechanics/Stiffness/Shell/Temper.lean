module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Tamed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.NormNum

/-! The expected square of a random array on a cube with weights cut off at a
threshold is of the order of the power 26/25 of the small parameter, if the
fourth moment of its average has the order 18/5 and its energy the order one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : Site → Ω → ℝ} {W : LatticeBond → Ω → ℝ} {a : Site} {m : ℕ}

omit [IsProbabilityMeasure μ] in
/-- The second moment of the mean of a power of the weights. -/
theorem lintegral_strain (hW : ∀ e, Measurable (W e)) {C : ℝ≥0∞}
    (hC : ∀ e, ∫⁻ ω, ENNReal.ofReal (W e ω) ^ 114 ∂μ ≤ C) (hm : 0 < m) :
    ∫⁻ ω, bulkStrain W a m ω ^ (2:ℝ) ∂μ ≤ 9 * C := by
  let B := bondsIn (cube a m)
  let v : ℝ≥0∞ := (m:ℝ≥0∞) ^ 3
  have h0 : v ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hm.ne')
  have h1 : v ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)
  have hB : (B.card : ℝ≥0∞) ≤ 3 * v := card_bondsIn_le a m
  have hf (e : LatticeBond) : Measurable fun ω => (ENNReal.ofReal (W e ω) ^ 57) ^ (2:ℝ) :=
    ((hW e).ennreal_ofReal.pow_const _).pow_const _
  have h2 (ω : Ω) : bulkStrain W a m ω ^ (2:ℝ) ≤
      v⁻¹ ^ (2:ℝ) * (B.card * ∑ e ∈ B, (ENNReal.ofReal (W e ω) ^ 57) ^ (2:ℝ)) := by
    rw [bulkStrain, div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, mul_comm]
    refine mul_le_mul_right ?_ _
    have := ENNReal.rpow_sum_le_const_mul_sum_rpow B
      (fun e => ENNReal.ofReal (W e ω) ^ 57) (one_le_two (α := ℝ))
    norm_num only [ENNReal.rpow_one] at this
    exact this
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_const_mul _ ((Finset.measurable_fun_sum _ fun e _ => hf e).const_mul _),
    lintegral_const_mul _ (Finset.measurable_fun_sum _ fun e _ => hf e),
    lintegral_finsetSum _ fun e _ => hf e]
  have h3 (e : LatticeBond) : ∫⁻ ω, (ENNReal.ofReal (W e ω) ^ 57) ^ (2:ℝ) ∂μ ≤ C := by
    refine (le_of_eq (lintegral_congr fun ω => ?_)).trans (hC e)
    rw [ENNReal.rpow_two, ← pow_mul]
  calc _ ≤ v⁻¹ ^ (2:ℝ) * (3 * v * (3 * v * C)) := by
        refine mul_le_mul_right (mul_le_mul' hB ?_) _
        refine (Finset.sum_le_card_nsmul _ _ _ fun e _ => h3 e).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_left hB _
    _ = (v⁻¹ * v) * (v⁻¹ * v) * (9 * C) := by rw [ENNReal.rpow_two]; ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 h1, one_mul, one_mul]

/-- The weighted square with weights below the threshold. -/
theorem exists_temper (hl : IsLoose μ D) (hDm : ∀ x, Measurable (D x))
    (hD : ∀ᵐ ω ∂μ, ∀ x, 1 ≤ D x ω) (hWm : ∀ e, Measurable (W e)) (hW : ∀ᵐ ω ∂μ, ∀ e, 0 < W e ω)
    {C₁ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤) (hWk : ∀ e, ∫⁻ ω, ENNReal.ofReal (W e ω) ^ 114 ∂μ ≤ C₁)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ V : Site → Ω → ℝ,
      (∀ x, AEMeasurable (V x) μ) → ∀ (a : Site) (m : ℕ) (s : ℝ≥0∞) (τ : ℝ), 0 < m → s ≤ 1 →
        1 ≤ (m:ℝ≥0∞) ^ 3 * ENNReal.ofReal (τ ^ (-(9/5) : ℝ)) →
          ∫⁻ ω, (∑ x ∈ cube a m, ‖V x ω‖ₑ) ^ (4:ℝ) ∂μ ≤
            ((m:ℝ≥0∞) ^ 3) ^ (4:ℝ) * (A * s ^ (18/5 : ℝ)) →
          ∫⁻ ω, ∑ e ∈ bondsIn (cube a m), ENNReal.ofReal ((V (target e) ω - V e.1 ω) ^ 2 / W e ω) ∂μ ≤
            m * (A * s) →
            ∫⁻ ω, ∑ x ∈ cube a m, tame D τ x ω * ‖V x ω‖ₑ ^ (2:ℝ) ∂μ ≤
              (m:ℝ≥0∞) ^ 3 * (C * s ^ (26/25 : ℝ)) := by
  obtain ⟨K, hK, hload⟩ := hl.exists_load hDm (r := 30/17) (by norm_num) (by norm_num) 46 (by norm_num)
  let c := 4 * ENNReal.ofReal (sobolevConst (57/29) ^ (19/10 : ℝ))
  let Z := 1 + K + (1 + 9 * C₁)
  have hp {x : ℝ≥0∞} (hx : x ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) : x ^ r ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hr hx
  have hZ : Z ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hK⟩,
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by simp) hC₁⟩⟩
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  refine ⟨2 * (A ^ (1/2 : ℝ) * (1 + K) ^ (1/2 : ℝ)) + c * (A ^ (19/20 : ℝ) *
    (A ^ (1/2 : ℝ) * Z ^ (1/2 : ℝ)) ^ (1/20 : ℝ)), ?_, fun V hV a m s τ hm hs hτ h4 hE => ?_⟩
  · refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top
      (hp hA (by norm_num)) (hp (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hK⟩) (by norm_num))),
      ENNReal.mul_ne_top hc (ENNReal.mul_ne_top (hp hA (by norm_num)) (hp (ENNReal.mul_ne_top
        (hp hA (by norm_num)) (hp hZ (by norm_num))) (by norm_num)))⟩
  let v : ℝ≥0∞ := (m:ℝ≥0∞) ^ 3
  have hm0 : (m:ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have hm1 : (m:ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hv0 : v ≠ 0 := pow_ne_zero 3 hm0
  have hv1 : v ≠ ⊤ := ENNReal.pow_ne_top hm1
  have hr0 {r : ℝ} (hr : 0 ≤ r) : (v ^ r)⁻¹ * v ^ r = 1 := by
    refine ENNReal.inv_mul_cancel (fun h => ?_) (hp hv1 hr)
    rcases ENNReal.rpow_eq_zero_iff.mp h with h | h
    exacts [hv0 h.1, hv1 h.1]
  have m1 : AEMeasurable (bulkMean V a m) μ :=
    (Finset.aemeasurable_fun_sum _ fun x _ => (hV x).eNorm).div_const _
  have m2 : AEMeasurable (bulkLoad D τ a m) μ :=
    ((Finset.measurable_fun_sum _ fun x _ => (measurable_tame hDm τ x).pow_const _).div_const
      _).aemeasurable
  have m3 : AEMeasurable (bulkSlope W V a m) μ :=
    (Finset.aemeasurable_fun_sum _ fun e _ => ((((hV _).sub (hV _)).pow_const 2).div
      (hWm e).aemeasurable).ennreal_ofReal).div_const _
  have m4 : AEMeasurable (bulkStrain W a m) μ :=
    ((Finset.measurable_fun_sum _ fun e _ => (hWm e).ennreal_ofReal.pow_const _).div_const
      _).aemeasurable
  have b1 : ∫⁻ ω, bulkMean V a m ω ^ (4:ℝ) ∂μ ≤ A * s ^ (18/5 : ℝ) := by
    have h (ω : Ω) : bulkMean V a m ω ^ (4:ℝ) =
        (v ^ (4:ℝ))⁻¹ * (∑ x ∈ cube a m, ‖V x ω‖ₑ) ^ (4:ℝ) := by
      rw [bulkMean, div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.inv_rpow,
        mul_comm]
    rw [lintegral_congr h, lintegral_const_mul'' _
      ((Finset.aemeasurable_fun_sum _ fun x _ => (hV x).eNorm).pow_const _)]
    refine (mul_le_mul_right h4 _).trans (le_of_eq ?_)
    rw [← mul_assoc, hr0 (by norm_num), one_mul]
  have b2 : ∫⁻ ω, bulkLoad D τ a m ω ^ (46:ℝ) ∂μ ≤ K := by
    have h (ω : Ω) : bulkLoad D τ a m ω ^ (46:ℝ) =
        (v ^ (46:ℝ))⁻¹ * (∑ x ∈ cube a m, tame D τ x ω ^ (30/17 : ℝ)) ^ (46:ℝ) := by
      rw [bulkLoad, div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.inv_rpow,
        mul_comm]
    rw [lintegral_congr h, lintegral_const_mul _ ((Finset.measurable_fun_sum _ fun x _ =>
      (measurable_tame hDm τ x).pow_const _).pow_const _)]
    have h5 := hload (cube a m) v τ (by rw [cube_card]; exact le_of_eq (Nat.cast_pow m 3)) hτ
    refine (mul_le_mul_right h5 _).trans (le_of_eq ?_)
    rw [mul_comm K, ← mul_assoc]
    exact (congrArg (· * K) (hr0 (r := 46) (by norm_num))).trans (one_mul K)
  have b3 : ∫⁻ ω, bulkSlope W V a m ω ∂μ ≤ A * s := by
    have h (ω : Ω) : bulkSlope W V a m ω = (m:ℝ≥0∞)⁻¹ * ∑ e ∈ bondsIn (cube a m),
        ENNReal.ofReal ((V (target e) ω - V e.1 ω) ^ 2 / W e ω) := by
      rw [bulkSlope, div_eq_mul_inv, mul_comm]
    have hq (e : LatticeBond) : AEMeasurable (fun ω =>
        ENNReal.ofReal ((V (target e) ω - V e.1 ω) ^ 2 / W e ω)) μ :=
      ((((hV _).sub (hV _)).pow_const 2).div (hWm e).aemeasurable).ennreal_ofReal
    rw [lintegral_congr h, lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun e _ => hq e)]
    refine (mul_le_mul_right hE _).trans (le_of_eq ?_)
    rw [← mul_assoc, ENNReal.inv_mul_cancel hm0 hm1, one_mul]
  have b4 := lintegral_strain (a := a) hWm hWk hm
  have k1 := lintegral_mean_load m1 m2 b1 b2
  have k2 := lintegral_blend m1 m2 m3 m4 b1 b2 b3 b4
  refine (lintegral_mono_ae ((hD.and hW).mono fun ω h =>
    sum_tame_le (a := a) (τ := τ) hm h.1 h.2 V)).trans ?_
  rw [lintegral_const_mul' _ _ hv1]
  refine mul_le_mul_right ?_ _
  have m5 : AEMeasurable (fun ω => 2 * (bulkMean V a m ω ^ (2:ℝ) * bulkLoad D τ a m ω)) μ :=
    ((m1.pow_const _).mul m2).const_mul _
  rw [lintegral_add_left' m5, lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul' _ _ hc]
  refine (add_le_add (mul_le_mul_right k1 _) (mul_le_mul_right k2 _)).trans ?_
  have e1 : (A * s ^ (18/5 : ℝ)) ^ (1/2 : ℝ) = A ^ (1/2 : ℝ) * s ^ (9/5 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have e2 : s ^ (9/5 : ℝ) ≤ s ^ (26/25 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_ge hs (by norm_num)
  have e3 : (A * s) ^ (19/20 : ℝ) * (A ^ (1/2 : ℝ) * s ^ (9/5 : ℝ) * Z ^ (1/2 : ℝ)) ^ (1/20 : ℝ) =
      A ^ (19/20 : ℝ) * (A ^ (1/2 : ℝ) * Z ^ (1/2 : ℝ)) ^ (1/20 : ℝ) * s ^ (26/25 : ℝ) := by
    rw [mul_right_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ (s ^ (9/5 : ℝ)) (by norm_num), ← ENNReal.rpow_mul]
    calc _ = A ^ (19/20 : ℝ) * (A ^ (1/2 : ℝ) * Z ^ (1/2 : ℝ)) ^ (1/20 : ℝ) *
          (s ^ (19/20 : ℝ) * s ^ (9/5 * (1/20) : ℝ)) := by ring
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
  rw [e1, e3, add_mul]
  refine add_le_add ?_ (le_of_eq (by ring))
  calc _ = 2 * (A ^ (1/2 : ℝ) * (1 + K) ^ (1/2 : ℝ)) * s ^ (9/5 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_right e2 _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
