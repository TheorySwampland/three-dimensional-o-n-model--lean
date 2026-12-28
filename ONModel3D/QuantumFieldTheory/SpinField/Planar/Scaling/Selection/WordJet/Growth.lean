module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial losses in the logarithmic window. The uniform input
moment for each coefficient is taken on the original law, with no
product of unconditioned marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Asymptotics Filter Finset Real
open scoped Topology

variable {ι : Type*} {l : Filter ι} {t : ι → Table} {a : ι → ℝ} {B : ℝ}

theorem log_cost (ha : Meet.PositiveScale l a)
    (hl : ∀ᶠ s in l, ((t s).legs.card : ℝ) ≤ B * Meet.window a s)
    {K : ℝ} (hK : 0 ≤ K) (d : ℕ) :
    ∀ᶠ s in l, (((t s).legs.card + 1 : ℝ) * K)^d ≤ (√(a s))⁻¹ := by
  have hz : Tendsto a l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ha.zero, ha.pos⟩
  have hi : Tendsto (fun s => (a s)⁻¹) l atTop := tendsto_inv_nhdsGT_zero.comp hz
  let U := 2 * (|B|+1) * K
  have hu := ((isLittleO_pow_log_id_atTop (n := d*2)).const_mul_left (U^(d*2))).comp_tendsto hi
  filter_upwards [ha.pos, ha.large, hl, (tendsto_log_atTop.comp hi).eventually_ge_atTop 1,
    hu.bound zero_lt_one] with s hs hwin hlen hlog hbound
  change (1 : ℝ) ≤ log (a s)⁻¹ at hlog
  have h₁ : ((t s).legs.card + 1 : ℝ) * K ≤ U * log (a s)⁻¹ := by
    have h₂ : Meet.window a s ≤ 2 * log (a s)⁻¹ := by
      rw [Meet.window, Real.log_inv]
      rw [Real.log_inv] at hlog
      linarith only [hlog]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg B)
    have h₄ := hlen.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (zero_le_one.trans hwin))
    unfold U
    rw [mul_right_comm (2 * (|B|+1)) K]
    exact mul_le_mul_of_nonneg_right (by linarith only [h₃, h₄, hlog]) hK
  change ‖U^(d*2) * log (a s)⁻¹ ^ (d*2)‖ ≤ 1 * ‖(a s)⁻¹‖ at hbound
  rw [one_mul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)] at hbound
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul, inv_pow, sq_sqrt hs.le]
  exact (pow_le_pow_left₀ (by positivity) h₁ _).trans (by
    rw [mul_pow]; exact (le_abs_self _).trans hbound)

/-- After fixing the desired moment and degree, clipping the entire
table costs at most one inverse power of the scale. -/
theorem individual_moment (ha : Meet.PositiveScale l a)
    (hl : ∀ᶠ s in l, ((t s).legs.card : ℝ) ≤ B * Meet.window a s)
    (h : ∀ j d : ℕ, ∀ᶠ s in l, (t s).Individual (√(a s))⁻¹ j d (√(a s))⁻¹)
    (m d : ℕ) :
    ∀ᶠ s in l, (t s).moment m (√(a s))⁻¹ d * a s ≤ 1 := by
  have hi := (eventually_all_finset (range (m+1))).mpr fun j _ => h j d
  filter_upwards [ha.pos, hi, log_cost ha hl (by positivity : 0 ≤ 48*(m+1:ℝ)) (d+1)]
    with s hs hx hu
  have he := ((t s).moment_le hx).trans (mul_le_mul_of_nonneg_right hu (by positivity))
  rw [← sq, inv_pow, sq_sqrt hs.le] at he
  exact (mul_le_mul_of_nonneg_right he hs.le).trans_eq (inv_mul_cancel₀ hs.ne')

/-- A common raw mark bound growing exponentially in the chosen depth
only loses a fixed power, uniformly for every truncation order. -/
theorem mark_cost (ha : Meet.PositiveScale l a) {D : ℕ} {F : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hF : ∀ᶠ s in l, 1 + F s ≤ exp (c * Meet.depth a D s)) :
    ∃ b : ℕ, ∀ᶠ s in l, (1 + F s) * a s^b ≤ 1 := by
  obtain ⟨b, hb⟩ := exists_nat_gt (c*(D+1:ℝ))
  have hg : ∀ᶠ s in l, c * Meet.depth a D s ≤ b * Meet.window a s := by
    filter_upwards [ha.large, ha.upper_depth D] with s hw hd
    refine (mul_le_mul_of_nonneg_left hd hc).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb.le (zero_le_one.trans hw)
  refine ⟨b+1, ?_⟩
  filter_upwards [hF, ha.pos, ha.growth b hg, ha.zero.eventually_le_const
    (inv_pos.mpr (exp_pos b))] with s hs hp hu hv
  rw [pow_succ, ← mul_assoc]
  exact (mul_le_mul ((mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le _)).trans hu) hv hp.le
    (exp_pos _).le).trans_eq (mul_inv_cancel₀ (exp_pos _).ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
