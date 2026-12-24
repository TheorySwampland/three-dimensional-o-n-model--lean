module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Row
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The norms of the orders 5/4, 6 and 30, the Hölder inequality for a product of
three factors, and the norm of a row of functions whose moments of order 5/4 have a
stretched exponential decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open MeasureTheory
open Frozen (stretched stretched_nonneg stretched_dist)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The order 5/4 of the derivatives. -/
def low : ℝ≥0∞ := ENNReal.ofReal (5/4)

theorem low_facts : low ≠ 0 ∧ low ≠ ∞ ∧ low.toReal = 5/4 ∧ 1 ≤ low := by
  refine ⟨(ENNReal.ofReal_pos.mpr (by norm_num)).ne', ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num), ?_⟩
  rw [low, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem holder_high : ENNReal.HolderTriple 30 6 5 := ⟨by
  have h (n : ℕ) (hn : 0 < n) : ((n:ℝ≥0∞))⁻¹ = ENNReal.ofReal ((n:ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
  have h1 := h 30 (by norm_num)
  have h2 := h 6 (by norm_num)
  have h3 := h 5 (by norm_num)
  push_cast at h1 h2 h3
  rw [h1, h2, h3, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

theorem holder_low : ENNReal.HolderTriple 5 low 1 := ⟨by
  have h3 : ((5:ℕ):ℝ≥0∞)⁻¹ = ENNReal.ofReal ((5:ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have h4 : low⁻¹ = ENNReal.ofReal ((5/4:ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), low]
  push_cast at h3
  rw [h3, h4, ← ENNReal.ofReal_add (by norm_num) (by norm_num), inv_one, ← ENNReal.ofReal_one]
  norm_num⟩

/-- The Hölder inequality for three factors with the orders 30, 5/4 and 6. -/
theorem integral_triple_le {Z Y G : Ω → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hZ : eLpNorm Z 30 μ ≤ ENNReal.ofReal a) (hY : eLpNorm Y low μ ≤ ENNReal.ofReal b)
    (hG : eLpNorm G 6 μ ≤ ENNReal.ofReal c) (hZm : AEStronglyMeasurable Z μ)
    (hYm : AEStronglyMeasurable Y μ) (hGm : AEStronglyMeasurable G μ) :
    Integrable (fun ω => Z ω * Y ω * G ω) μ ∧ ∫ ω, |Z ω * Y ω * G ω| ∂μ ≤ a * b * c := by
  have := holder_high
  have := holder_low
  have h1 : eLpNorm (Z • G) 5 μ ≤ ENNReal.ofReal (a * c) := by
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 30) (q := 6) hZm hGm).trans ?_
    rw [ENNReal.ofReal_mul ha]
    exact mul_le_mul' hZ hG
  have h2 : eLpNorm ((Z • G) • Y) 1 μ ≤ ENNReal.ofReal (a * b * c) := by
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 5) (q := low) (hZm.smul hGm) hYm).trans ?_
    rw [show a * b * c = a * c * b by ring, ENNReal.ofReal_mul (mul_nonneg ha hc)]
    exact mul_le_mul' h1 hY
  have e : ((Z • G) • Y) = fun ω => Z ω * Y ω * G ω := by
    funext ω
    simp only [Pi.smul_apply', Pi.mul_apply, smul_eq_mul]
    ring
  rw [e] at h2
  have hm : AEStronglyMeasurable (fun ω => Z ω * Y ω * G ω) μ := (hZm.mul hYm).mul hGm
  have hi : Integrable (fun ω => Z ω * Y ω * G ω) μ :=
    memLp_one_iff_integrable.mp (h2.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi, ?_⟩
  have h3 := integral_norm_eq_lintegral_eNorm hm
  simp only [Real.norm_eq_abs] at h3
  rw [h3, ← eLpNorm_one_eq_lintegral_eNorm hm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2

/-- The norm from a bounded moment. -/
theorem eLpNorm_le_of_moment {f : Ω → ℝ} {k : ℕ} (hk : 1 ≤ k) (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun ω => |f ω| ^ k) μ) {C : ℝ} (hC : 0 ≤ C) (h : ∫ ω, |f ω| ^ k ∂μ ≤ C ^ k) :
    eLpNorm f k μ ≤ ENNReal.ofReal C := by
  have hk0 : (k:ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1 : (0:ℝ) < k := by exact_mod_cast hk
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hk0 (ENNReal.natCast_ne_top k) hf, ENNReal.toReal_natCast]
  have e : ∫⁻ ω, ‖f ω‖ₑ ^ (k:ℝ) ∂μ = ENNReal.ofReal (∫ ω, |f ω| ^ k ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => by positivity)]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
  rw [e]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
    Real.pow_rpow_inv_natCast hC (by omega)]

/-- The norm of a row of functions with small moments of order 5/4 away from a site. -/
theorem exists_row_norm {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (f : Site → Ω → ℝ) (Q : Finset Site) (k : Site), (∀ z ∈ Q, AEStronglyMeasurable (f z) μ) →
      (∀ z ∈ Q, ∫⁻ ω, ENNReal.ofReal (|f z ω| ^ (5/4 : ℝ)) ∂μ ≤
        ENNReal.ofReal (C * Real.exp (-(c * dist z k ^ (1/4 : ℝ))))) →
          eLpNorm (fun ω => ∑ z ∈ Q, f z ω) low μ ≤ ENNReal.ofReal A := by
  let c' := 4/5 * c
  have hc' : 0 < c' := by positivity
  let C' := C ^ (4/5 : ℝ)
  have hC' : 0 ≤ C' := Real.rpow_nonneg hC _
  refine ⟨C' * ∑' z, stretched c' z, mul_nonneg hC' (total_nonneg _), fun f Q k hm hf => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := low_facts
  have hterm (z) (hz : z ∈ Q) : eLpNorm (f z) low μ ≤ ENNReal.ofReal (C' * stretched c' (z - k)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 h1 (hm z hz), h2]
    have e : ∫⁻ ω, ‖f z ω‖ₑ ^ (5/4 : ℝ) ∂μ = ∫⁻ ω, ENNReal.ofReal (|f z ω| ^ (5/4 : ℝ)) ∂μ :=
      lintegral_congr fun ω => by
        rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    rw [e]
    refine (ENNReal.rpow_le_rpow (hf z hz) (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul, stretched_dist, dist_comm k z]
    refine congrArg ENNReal.ofReal (congrArg₂ (· * ·) ?_ (congrArg Real.exp ?_))
    · norm_num [C']
    · simp only [c']
      ring
  have e : (fun ω => ∑ z ∈ Q, f z ω) = ∑ z ∈ Q, f z := by
    funext ω
    rw [Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le h3).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg hC' (stretched_nonneg _ _),
    ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (row_le hc' Q k) hC')

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
