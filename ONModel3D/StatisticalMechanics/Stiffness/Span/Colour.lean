module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Tone
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Quadrant derivatives of the raised heights of both colours. With the factor of
both amplitudes the logarithmic derivative is at most a constant times the portion
of the neighbours of the turned site, and one more at the turned site itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Color (amplitude height swirlAt)
open Local (star Reads)
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {Λ : Finset Site} {k z : Site}

theorem unit_mul_le {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : x * x ≤ 1 :=
  (mul_le_of_le_one_left h.1 h.2).trans h.2

/-- The factor of both amplitudes. -/
def sway (E : Axes N) (k : Site) (η : SpinConfiguration N) : ℝ := amplitude E.p η k * amplitude E.q η k

theorem continuous_coordinate (u : SpinSpace N) (k : Site) :
    Continuous fun η : SpinConfiguration N => ⟪u, (η k).val⟫_ℝ :=
  continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp (continuous_apply k))

/-- The raised heights of the first colour. -/
theorem flows_first (hβ : 0 < β) (hk : k ∈ neighborhood Λ) (hz : z ∈ neighborhood Λ) :
    ∃ D, Flows E k (inner E (neighborhood Λ : Set Site)) (lit β E) (sway E k)
      (fun η => (if z = k then 1 else 0) + rigidity β * portion β E.p (star k) z η)
      (fun η => raised β Λ (amplitude E.p η) z) D := by
  have hr : Reads {z} fun p : Local.Tables => sign (p.1 z) := fun p q h =>
    congrArg sign (h z (Finset.mem_singleton_self z)).1
  have e1 (η) : tone β Λ E.p z η = ∫ p, sign (p.1 z) ∂Local.pairLaw β 0 E (some Λ) η :=
    (integral_first β E Λ η fun ω => sign (ω z)).symm
  refine ⟨_, flows_raised hβ (amplitude_mem_p E) hz (j := fun η => -⟪E.q, (η k).val⟫_ℝ)
    (t := turn β E Λ k fun p => sign (p.1 z)) (fun η hη z hz => abs_pos.mpr (hη z hz).1.ne')
    (fun η hη z => (hη z).1) (continuous_coordinate E.q k).neg (continuous_turn hr) ?_
    (fun η hη => ?_) (fun η hη => ?_) (fun η => ?_) fun η => ?_⟩
  · simp only [funext e1]
    exact Cut.Slope.continuous_pair (fun _ => hr) (fun _ => continuous_const) Λ
  · simp only [Local.amplitude_swirlAt]
    split_ifs with h
    · subst h
      simp only [Function.update_self]
      exact Local.hasDerivAt_p_swirl E (η z) (hη z hz).1
    · simp only [Function.update_of_ne h]
      exact hasDerivAt_const _ _
  · simp only [e1]
    exact hasDerivAt_turn hβ.le hr (hη k hk).1 (hη k hk).2
  · have h1 := amplitude_mem_p E η k
    have h2 := amplitude_mem_q E η k
    rw [mul_neg, abs_neg, sway, abs_mul, abs_of_nonneg (mul_nonneg h1.1 h2.1), mul_assoc]
    exact mul_le_of_le_one_right h1.1 (unit_mul_le h2)
  · have h1 := amplitude_mem_p E η k
    have h2 := amplitude_mem_q E η k
    have h3 := pull_nonneg hβ.le (fun z => (amplitude_mem_p E η z).1) (some Λ) k z
    rw [turn_first, mul_neg, abs_neg, sway, abs_of_nonneg (mul_nonneg (mul_nonneg h1.1 h2.1)
      (mul_nonneg h2.1 h3)), mul_assoc, ← mul_assoc (amplitude E.q η k)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h3 (unit_mul_le h2)) h1.1

/-- The raised heights of the second colour. -/
theorem flows_second (hβ : 0 < β) (hk : k ∈ neighborhood Λ) (hz : z ∈ neighborhood Λ) :
    ∃ D, Flows E k (inner E (neighborhood Λ : Set Site)) (lit β E) (sway E k)
      (fun η => (if z = k then 1 else 0) + rigidity β * portion β E.q (star k) z η)
      (fun η => raised β Λ (amplitude E.q η) z) D := by
  have hr : Reads {z} fun p : Local.Tables => sign (p.2 z) := fun p q h =>
    congrArg sign (h z (Finset.mem_singleton_self z)).2
  have e1 (η) : tone β Λ E.q z η = ∫ p, sign (p.2 z) ∂Local.pairLaw β 0 E (some Λ) η :=
    (integral_second β E Λ η fun ω => sign (ω z)).symm
  refine ⟨_, flows_raised hβ (amplitude_mem_q E) hz (j := fun η => ⟪E.p, (η k).val⟫_ℝ)
    (t := turn β E Λ k fun p => sign (p.2 z)) (fun η hη z hz => abs_pos.mpr (hη z hz).2.ne')
    (fun η hη z => (hη z).2) (continuous_coordinate E.p k) (continuous_turn hr) ?_
    (fun η hη => ?_) (fun η hη => ?_) (fun η => ?_) fun η => ?_⟩
  · simp only [funext e1]
    exact Cut.Slope.continuous_pair (fun _ => hr) (fun _ => continuous_const) Λ
  · simp only [Local.amplitude_swirlAt]
    split_ifs with h
    · subst h
      simp only [Function.update_self]
      exact Local.hasDerivAt_q_swirl E (η z) (hη z hz).2
    · simp only [Function.update_of_ne h]
      exact hasDerivAt_const _ _
  · simp only [e1]
    exact hasDerivAt_turn hβ.le hr (hη k hk).1 (hη k hk).2
  · have h1 := amplitude_mem_p E η k
    have h2 := amplitude_mem_q E η k
    rw [sway, abs_mul, abs_of_nonneg (mul_nonneg h1.1 h2.1), mul_right_comm]
    exact mul_le_of_le_one_left h2.1 (unit_mul_le h1)
  · have h1 := amplitude_mem_p E η k
    have h2 := amplitude_mem_q E η k
    have h3 := pull_nonneg hβ.le (fun z => (amplitude_mem_q E η z).1) (some Λ) k z
    rw [turn_second, sway, abs_of_nonneg (mul_nonneg (mul_nonneg h1.1 h2.1)
      (mul_nonneg h1.1 h3)), mul_comm (amplitude E.p η k) (amplitude E.q η k), mul_assoc,
      ← mul_assoc (amplitude E.p η k)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h3 (unit_mul_le h1)) h2.1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
