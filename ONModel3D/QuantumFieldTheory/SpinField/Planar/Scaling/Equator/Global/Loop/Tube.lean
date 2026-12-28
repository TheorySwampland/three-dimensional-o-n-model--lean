module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop
import Mathlib.Tactic.Positivity

/-! Absolute angular bounds for a signed latitude loop. There are
exactly eight times the mesh index many short-end terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop

open Filter Set
open scoped Topology

open MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}

/-- The angular step in a mesh of sixteen times the index many arcs. -/
def arc (n : ℕ) : ℝ := π / (8 * n)

/-- Signed information on the loop, with the end corrections indexed
by the two extremes of the actual integer table. -/
def circle (J : ℝ → Ω → ℝ) (d : ℝ → ℕ → ℕ → Ω → ℝ)
    (T : ℝ) (n : ℕ) (z : Ω) : ℝ :=
  J T z - 2 * ∑ l ∈ Finset.Ioc (4 * n) (12 * n), d T n l z

variable {J : ℝ → Ω → ℝ} {d : ℝ → ℕ → ℕ → Ω → ℝ}

theorem arc_sum {n : ℕ} (hn : 0 < n) (a : ℝ) :
    ∑ _l ∈ Finset.Ioc (4 * n) (12 * n), arc n * a = π * a := by
  rw [Finset.sum_const, Nat.card_Ioc, show 12*n - 4*n = 8*n by omega,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, arc, ← mul_assoc,
    mul_div_cancel₀ _ (by positivity : (8 : ℝ) * n ≠ 0)]

/-- Sum the short-tube estimates before taking the fine mesh limit.
The envelope may depend on the strength of the source. -/
theorem circle_bound {T a : ℝ} {n : ℕ} (hn : 0 < n) (hJ : Integrable (J T) ρ)
    (hd : ∀ l ∈ Finset.Ioc (4 * n) (12 * n), Integrable (d T n l) ρ ∧
      (∫ z, |d T n l z| ∂ρ) ≤ arc n * a) :
    (∫ z, |circle J d T n z| ∂ρ) ≤ (∫ z, |J T z| ∂ρ) + 2 * (π * a) := by
  let s := Finset.Ioc (4 * n) (12 * n)
  have hsum : ∀ l ∈ s, Integrable (fun z => |d T n l z|) ρ :=
    fun l hl => (hd l hl).1.abs
  have hbound : (∫ z, |circle J d T n z| ∂ρ) ≤
      ∫ z, |J T z| + 2 * ∑ l ∈ s, |d T n l z| ∂ρ := by
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (hJ.abs.add ((integrable_finsetSum s hsum).const_mul 2)) (.of_forall fun z => ?_)
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ s) two_pos.le
  rw [integral_add hJ.abs ((integrable_finsetSum s hsum).const_mul 2),
    integral_const_mul, integral_finsetSum s hsum] at hbound
  rw [← arc_sum hn a]
  exact hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun l hl => (hd l hl).2) two_pos.le))

/-- A remainder vanishing at fixed T needs no uniform estimate
as the source strength grows. -/
theorem circle_limsup {T a : ℝ} {e : ℕ → ℝ}
    (hJ : Integrable (J T) ρ) (he : Tendsto e atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, ∀ l ∈ Finset.Ioc (4 * n) (12 * n), Integrable (d T n l) ρ ∧
      (∫ z, |d T n l z| ∂ρ) ≤ arc n * (a + e n)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => ∫ z, |circle J d T n z| ∂ρ) ∧
    limsup (fun n => ∫ z, |circle J d T n z| ∂ρ) atTop ≤
      (∫ z, |J T z| ∂ρ) + 2 * (π * a) := by
  have ht := (((he.const_add a).const_mul π).const_mul 2).const_add (∫ z, |J T z| ∂ρ)
  rw [add_zero] at ht
  have hle := ((eventually_gt_atTop 0).and hd).mono fun _ h =>
    circle_bound h.1 hJ h.2
  exact ⟨ht.isBoundedUnder_le.mono_le hle,
    (limsup_le_limsup hle (isCoboundedUnder_le_of_le atTop
      (fun _ => integral_nonneg fun _ => abs_nonneg _)) ht.isBoundedUnder_le).trans_eq ht.limsup_eq⟩

theorem arc_tendsto : Tendsto arc atTop (𝓝[>] 0) := by
  have h : Tendsto (fun n : ℕ => (8 : ℝ) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop h,
    (eventually_gt_atTop 0).mono fun n hn => show 0 < arc n from div_pos pi_pos (by positivity)⟩

/-- The short-end correction h^(1/8) log(e/h) still tends to zero
after summing the complete angular mesh. -/
theorem short_end_tendsto (C : ℝ) :
    Tendsto (fun n => C * (arc n ^ (1 / 8 : ℝ) * log (exp 1 / arc n))) atTop (𝓝 0) := by
  have hp : (0 : ℝ) < 1 / 8 := by positivity
  have hz := (arc_tendsto.mono_right nhdsWithin_le_nhds).rpow_const (.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at hz
  have ht := (hz.sub ((tendsto_log_mul_rpow_nhdsGT_zero hp).comp arc_tendsto)).const_mul C
  rw [sub_zero, mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [arc_tendsto.eventually self_mem_nhdsWithin] with n hn
  rw [Function.comp_apply, log_div (exp_pos _).ne' (show 0 < arc n from hn).ne',
    log_exp, mul_sub _ 1, mul_one, mul_comm (log _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop
end
