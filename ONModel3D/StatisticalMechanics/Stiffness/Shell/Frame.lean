module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Reading
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Replace
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Moment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The representatives of the bonds and their weights, and the retained set, form
a frame for the abstract estimate of the jumps, continuity/variable.md (3) and
(4). At a retained site both heights are bounded below, so the site itself is
joined to the representatives of its bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Geometry (bondsIn)
open Stiffness.Compact (conductance)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

theorem target_ne (e : LatticeBond) : target e ≠ e.1 := by
  intro h
  have := congrFun h e.2
  simp [target] at this

theorem measurable_fan (hβ : 0 ≤ β) (E : Axes N) (k : ℕ) (x : Site) :
    Measurable fun σ : SpinConfiguration N => Span.fan β (height β 0 (amplitude E.p σ))
      (height β 0 (amplitude E.q σ)) k x := by
  have hp := Compact.measurable_height_axis (N := N) hβ E.norm_p
  have hq := Compact.measurable_height_axis (N := N) hβ E.norm_q
  refine Finset.measurable_fun_sum _ fun d _ => (Finset.measurable_fun_sum _ fun j _ => ?_).inv
  exact ((((hq _).mul (hp _)).add ((hq _).mul (hp _))).const_mul β).inv

theorem agent_eq_iff (e : LatticeBond) (σ : SpinConfiguration N) : Span.agent β E n e σ = e.1 ↔
    Span.fan β (height β 0 (amplitude E.p σ)) (height β 0 (amplitude E.q σ)) (3 * n) (target e) ≤
      Span.fan β (height β 0 (amplitude E.p σ)) (height β 0 (amplitude E.q σ)) (3 * n) e.1 := by
  rw [Span.agent, Span.pick]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (target_ne e) h

theorem agent_member (e : LatticeBond) (σ : SpinConfiguration N) :
    Span.agent β E n e σ = e.1 ∨ Span.agent β E n e σ = target e := by
  rw [Span.agent, Span.pick]
  split_ifs
  exacts [.inl rfl, .inr rfl]

theorem agent_cover (e : LatticeBond) (σ : SpinConfiguration N) :
    Span.agent β E n e (cover E σ) = Span.agent β E n e σ := by
  rw [Span.agent, Span.agent, amplitude_p_cover, amplitude_q_cover]

theorem energyAt_cover (i : Site) (u : Site → ℝ) (σ : SpinConfiguration N) :
    Span.energyAt β E n i u (cover E σ) = Span.energyAt β E n i u σ := by
  rw [Span.energyAt, Span.energyAt, amplitude_p_cover, amplitude_q_cover]

/-- The energy in the window of a site. -/
theorem window_eq (hβ : 0 ≤ β) (i : Site) (u : Site → ℝ) (σ : SpinConfiguration N) :
    window (Span.reach n) (fun e => rise (conductance β E) u e σ) i =
      ENNReal.ofReal (Span.energyAt β E n i u σ) := by
  have h (e : LatticeBond) : 0 ≤ conductance β E e σ * (u (target e) - u e.1) ^ 2 :=
    mul_nonneg (Compact.conductance_mem hβ e σ).1 (sq_nonneg _)
  exact (ENNReal.ofReal_sum_of_nonneg fun e _ => h e).symm

/-- A square bounded by the weight times the energy is a jump. -/
theorem enorm_le_jump (hβ : 0 ≤ β) {C a : ℝ} (hC : 0 ≤ C) {i : Site} {u : Site → ℝ}
    {σ : SpinConfiguration N}
    (h : a ^ 2 ≤ C * (Span.cost β E n i σ * Span.energyAt β E n i u σ)) :
    ‖a‖ₑ ≤ ENNReal.ofReal √C * jump (Span.reach n) (conductance β E) (Span.cost β E n) u i σ := by
  have h1 : 0 ≤ Span.cost β E n i σ := zero_le_one.trans (Span.one_le_cost hβ E n i σ)
  have h2 : 0 ≤ Span.energyAt β E n i u σ := Finset.sum_nonneg fun e _ =>
    mul_nonneg (Compact.conductance_mem hβ e σ).1 (sq_nonneg _)
  rw [jump, window_eq hβ, ← ENNReal.ofReal_mul h1, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg h1 h2)
    (by norm_num), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.eNorm_eq_ofReal_abs,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hC]
  exact ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt h)

/-- The representatives of the bonds and the retained set. -/
theorem exists_posts (hβ : 0 < β) (hs : Span.HasSpan β E ν n) (hr : Retain.HasRetainedSet β E ν t) :
    ∃ K : ℝ≥0∞, Posts ν.toMeasure K (Span.reach n) (conductance β E) (Span.cost β E n)
      (Span.agent β E n) (seat β E t) := by
  obtain ⟨C₁, h₁⟩ := hs.bond
  obtain ⟨C₂, h₂⟩ := hs.site
  have ht := hr.positive
  let K₁ := ENNReal.ofReal √(max C₁ 0)
  let K₂ := ENNReal.ofReal √(max C₂ 0 / (2 * t ^ 2))
  have hb : ∀ᵐ σ ∂ν.toMeasure, ∀ (u : Site → ℝ) (i : Site), ∀ e ∈ Span.near i, ∀ f ∈ Span.near i,
      ‖u (Span.agent β E n e σ) - u (Span.agent β E n f σ)‖ₑ ≤
        K₁ * jump (Span.reach n) (conductance β E) (Span.cost β E n) u i σ := by
    filter_upwards [Span.ae_cover h₁] with σ hσ u i e he f hf
    have h := hσ u i e he f hf
    rw [agent_cover, agent_cover, Span.cost_cover, energyAt_cover] at h
    refine enorm_le_jump hβ.le (le_max_right _ _) (h.trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg ?_ ?_)
    · exact zero_le_one.trans (Span.one_le_cost hβ.le E n i σ)
    · exact Finset.sum_nonneg fun e _ => mul_nonneg (Compact.conductance_mem hβ.le e σ).1 (sq_nonneg _)
  refine ⟨K₁ + K₂, ?_, agent_member, fun e => ?_, hs.measurable,
    Compact.measurable_conductance hβ.le, .of_forall fun σ i => Span.one_le_cost hβ.le E n i σ,
    fun q hq hq' => ?_, ?_, ?_⟩
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  · simp only [agent_eq_iff]
    exact measurableSet_le (measurable_fan hβ.le E _ _) (measurable_fan hβ.le E _ _)
  · obtain ⟨C, hC⟩ := hs.moment q hq hq'
    refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun i => ?_⟩
    have h0 (σ : SpinConfiguration N) : 0 ≤ Span.cost β E n i σ :=
      zero_le_one.trans (Span.one_le_cost hβ.le E n i σ)
    rw [← lintegral_shade (E := E) ((hs.measurable i).ennreal_ofReal.pow_const q) fun σ => by
      rw [Span.cost_cover]]
    simp only [ENNReal.ofReal_rpow_of_nonneg (h0 _) hq.le]
    rw [← ofReal_integral_eq_lintegral_ofReal (hC i).1 (.of_forall fun σ =>
      Real.rpow_nonneg (h0 σ) q)]
    exact ENNReal.ofReal_le_ofReal (hC i).2
  · filter_upwards [hb] with σ hσ u i e he f hf
    exact (hσ u i e he f hf).trans (mul_le_mul_left le_self_add _)
  · filter_upwards [hb, Span.ae_cover h₂, ae_high hr] with σ hσ h3 h4 u x e he
    let i := seat β E t σ x
    have hi : ((i, 0) : LatticeBond) ∈ Span.near i := by
      have := (creep_near i 0 0).1
      rwa [creep_zero, add_zero] at this
    have h5 := h3 u i 0
    rw [amplitude_p_cover, amplitude_q_cover, agent_cover, Span.cost_cover, energyAt_cover] at h5
    have h6 : 0 ≤ Span.cost β E n i σ * Span.energyAt β E n i u σ :=
      mul_nonneg (zero_le_one.trans (Span.one_le_cost hβ.le E n i σ)) (Finset.sum_nonneg fun e _ =>
        mul_nonneg (Compact.conductance_mem hβ.le e σ).1 (sq_nonneg _))
    have h7 : ‖u (Span.agent β E n (i, 0) σ) - u i‖ₑ ≤
        K₂ * jump (Span.reach n) (conductance β E) (Span.cost β E n) u i σ := by
      refine enorm_le_jump hβ.le (by positivity) ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h8 : 2 * t ^ 2 ≤ height β 0 (amplitude E.p σ) i ^ 2 + height β 0 (amplitude E.q σ) i ^ 2 := by
        have h9 := pow_le_pow_left₀ ht.le (h4 x).1 2
        have h10 := pow_le_pow_left₀ ht.le (h4 x).2 2
        change _ ≤ height β 0 (amplitude E.p σ) i ^ 2 at h9
        change _ ≤ height β 0 (amplitude E.q σ) i ^ 2 at h10
        linarith
      calc _ = 2 * t ^ 2 * (u i - u (Span.agent β E n (i, 0) σ)) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
        _ ≤ C₂ * (Span.cost β E n i σ * Span.energyAt β E n i u σ) := by rwa [← mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) h6
    calc _ = ‖(u (Span.agent β E n e σ) - u (Span.agent β E n (i, 0) σ)) +
          (u (Span.agent β E n (i, 0) σ) - u i)‖ₑ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add (hσ u i e he _ hi) h7)
      _ = _ := by rw [add_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
