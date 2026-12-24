module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Power
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Transfer

/-! The response to a homogeneous field at zero spontaneous magnetization,
uniform-phase-diagram/ordering/bubble.md, (1), on every sequence of finite
quotients whose kernels become divisible by all integers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory Filter LeeYang PhaseDiagram
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState fieldFactor fieldFactor_le
  fieldFactor_pos)

variable {N : ℕ+} {β : ℝ}

theorem eventually_chart_injective (c : Covering) (k : ℕ) :
    ∀ᶠ n in atTop, Function.Injective (chart (c.map n) k) := by
  filter_upwards [c.fine (2^(k+2)) (by positivity)] with n hn x y hxy
  funext i
  have h1 : c.map n (corner k x - corner k y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hxy
  have h2 := hn _ h1 i
  have h3 : corner k x i - corner k y i = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h2 ?_
    have h4 := ZMod.val_lt (x i)
    have h5 := ZMod.val_lt (y i)
    simp only [corner]
    rw [abs_lt]
    omega
  have h6 : (x i).val = (y i).val := by
    simp only [corner] at h3
    omega
  exact ZMod.val_injective _ h6

/-- The magnetization is at most a constant times `h^(1/125)`, once the
variance of the projected squares is known. -/
theorem exists_level_bound (hN : 3 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hP : ∀ e b c : Fin N, e ≠ b → c ≠ b → c ≠ e → Projected β e b c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Covering) (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 → ∀ᶠ n in atTop,
      magnetization (fieldState β (c.map n) e h) e ≤ C * h^(1/125:ℝ) := by
  have hex (e : Fin N) : ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ᶠ k in atTop, level β (dyadicProjection k) e h ≤ C * h^(1/125:ℝ) := by
    have hu : (Finset.univ : Finset (Fin N)).card = N.val := by simp
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({e} : Finset (Fin N))) (t := Finset.univ) (by
        rw [hu, Finset.card_singleton]
        omega)
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({e, b} : Finset (Fin N))) (t := Finset.univ) (by
        rw [hu]
        exact Finset.card_le_two.trans_lt (by omega))
    rw [Finset.mem_singleton] at hb
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact exists_dyadic_bound (by omega) hβ hz (Ne.symm hb) hc.2 hc.1
      (hP e b c (Ne.symm hb) hc.2 hc.1)
  choose C hC hb using hex
  let M := ∑ e, C e
  have hM (e) : C e ≤ M := Finset.single_le_sum (fun e _ => (hC e).le) (Finset.mem_univ e)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun e _ => (hC e).le
  refine ⟨2 * M + 2, by positivity, fun c e h hh h1 => ?_⟩
  have hr : 0 < h^(1/125:ℝ) := by positivity
  have hrh : h ≤ h^(1/125:ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hh h1 (by norm_num : (1/125:ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  change ∀ᶠ n in atTop, level β (c.map n) e h ≤ (2 * M + 2) * h^(1/125:ℝ)
  by_cases h2 : 1/2 < h
  · refine .of_forall fun n => (level_le_one _ β e h).trans ?_
    nlinarith only [mul_nonneg hM0 hr.le, hrh, h2]
  have h2 : 2 * h ≤ 1 := by linarith [not_lt.mp h2]
  have hsurf : ∀ᶠ k : ℕ in atTop, 18 * β / (h * 2^(k+2)) ≤ h^(1/125:ℝ) := by
    have ht : Tendsto (fun k : ℕ => 18 * β / (h * (2:ℝ)^(k+2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (((tendsto_pow_atTop_atTop_of_one_lt
        (by norm_num : (1:ℝ) < 2)).comp (tendsto_add_atTop_nat 2)).const_mul_atTop hh)
    exact (ht.eventually_lt_const hr).mono fun k hk => hk.le
  obtain ⟨k, hk1, hk2⟩ := ((hb e (2*h) (by positivity) h2).and hsurf).exists
  filter_upwards [eventually_chart_injective c k] with n hn
  classical
  have hp : (2*h)^(1/125:ℝ) ≤ 2 * h^(1/125:ℝ) := by
    rw [Real.mul_rpow (by norm_num) hh.le]
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1/125:ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  calc
    level β (c.map n) e h ≤ level β (dyadicProjection k) e (2*h) + 18 * β / (h * 2^(k+2)) :=
      level_transfer _ k e hβ.le hn hh
    _ ≤ C e * (2*h)^(1/125:ℝ) + h^(1/125:ℝ) := add_le_add hk1 hk2
    _ ≤ M * (2 * h^(1/125:ℝ)) + h^(1/125:ℝ) := by
      gcongr
      exact hM e
    _ ≤ _ := by linarith

/-- The corresponding increase of the logarithm of the partition function. -/
theorem exists_factor_bound (hN : 3 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hP : ∀ e b c : Fin N, e ≠ b → c ≠ b → c ≠ e → Projected β e b c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Covering) (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 → ∀ᶠ n in atTop,
      Real.log (fieldFactor β (c.map n) e h) ≤
        C * h^(126/125:ℝ) * Fintype.card (c.Cell n) := by
  obtain ⟨C, hC, hb⟩ := exists_level_bound hN hβ hz hP
  refine ⟨C, hC, fun c e h hh h1 => ?_⟩
  filter_upwards [hb c e h hh h1] with n hn
  have h2 := Real.log_le_log (fieldFactor_pos β (c.map n) e h) (fieldFactor_le β (c.map n) e h)
  rw [Real.log_exp] at h2
  refine h2.trans ?_
  have h3 : h^(126/125:ℝ) = h * h^(1/125:ℝ) := by
    rw [show (126/125:ℝ) = 1 + 1/125 by norm_num, Real.rpow_add hh, Real.rpow_one]
  rw [h3]
  have hc : (0:ℝ) ≤ Fintype.card (c.Cell n) := Nat.cast_nonneg _
  calc
    _ ≤ h * (Fintype.card (c.Cell n) * (C * h^(1/125:ℝ))) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
