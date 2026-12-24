module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Power
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Tail
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A power tail of order q gives moments of every order below q. The weights
have moments of every order below 9/5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory Set
open Color (shade)
open Mark (Axes)

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

theorem one_le_weight {x y : Site → ℝ} (hβ : 0 ≤ β) (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z) (n : ℕ)
    (i : Site) : 1 ≤ weight β x y n i := by
  have hc (u v : Site) : 0 ≤ (conduct β x y u v)⁻¹ := inv_nonneg.mpr (mul_nonneg hβ
    (add_nonneg (mul_nonneg (hy u) (hx v)) (mul_nonneg (hy v) (hx u))))
  have hf (m : ℕ) (u : Site) : 0 ≤ fan β x y m u := Finset.sum_nonneg fun d _ =>
    inv_nonneg.mpr (Finset.sum_nonneg fun k _ => hc _ _)
  have h1 : 0 ≤ (hub β x y n i)⁻¹ := inv_nonneg.mpr (Finset.sum_nonneg fun l _ =>
    inv_nonneg.mpr (Finset.sum_nonneg fun e _ => hc _ _))
  have h2 : 0 ≤ ∑ e ∈ near i, (fan β x y (3 * n) e.1 + fan β x y (3 * n) (target e))⁻¹ :=
    Finset.sum_nonneg fun e _ => inv_nonneg.mpr (add_nonneg (hf _ _) (hf _ _))
  have h3 := inv_nonneg.mpr (Finset.sum_nonneg fun z (_ : z ∈ Directional.adjacent i) => hx z)
  have h4 := inv_nonneg.mpr (Finset.sum_nonneg fun z (_ : z ∈ Directional.adjacent i) => hy z)
  rw [weight]
  linarith only [h1, h2, h3, h4]

theorem one_le_cost (hβ : 0 ≤ β) (E : Axes N) (n : ℕ) (i : Site) (η : SpinConfiguration N) :
    1 ≤ cost β E n i η :=
  one_le_weight hβ (Color.height_nonneg hβ le_rfl fun z => (amplitude_mem_p E η z).1)
    (Color.height_nonneg hβ le_rfl fun z => (amplitude_mem_q E η z).1) n i

/-- The moments of the weights. -/
theorem HasJointTail.moments (hβ : 0 ≤ β) (hn : 1 ≤ n) (h : HasJointTail β E ν n) :
    HasMoments β E ν n := by
  intro p hp hq
  obtain ⟨C, hC⟩ := h 1
  have h1 (i : Site) (s : ℝ) (hs : 2 ≤ s) :
      (shade E ν).toMeasure.real {η | s < cost β E n i η} ≤ C * s ^ (-(9/5) : ℝ) := by
    have h2 := hC s hs (fun _ => i) fun j k hjk => (hjk (Subsingleton.elim j k)).elim
    simpa using h2
  have hC0 : 0 ≤ C := by
    have h2 := measureReal_nonneg.trans (h1 0 2 le_rfl)
    exact nonneg_of_mul_nonneg_left h2 (Real.rpow_pos_of_pos two_pos _)
  let K := p * (2 ^ p / p + C * (2 ^ (p - 9/5) / (9/5 - p)))
  have h3 (i : Site) := lintegral_rpow_le_of_tail (μ := (shade E ν).toMeasure)
    (fun η => zero_le_one.trans (one_le_cost hβ E n i η)) (measurable_cost hβ E hn i) hC0 hp hq (h1 i)
  refine ⟨K, fun i => ?_⟩
  have hm : Measurable fun η => cost β E n i η ^ p := (measurable_cost hβ E hn i).pow_const p
  have h0 (η) : 0 ≤ cost β E n i η ^ p :=
    Real.rpow_nonneg (zero_le_one.trans (one_le_cost hβ E n i η)) p
  have hK : 0 ≤ K := mul_nonneg hp.le (add_nonneg (by positivity)
    (mul_nonneg hC0 (div_nonneg (by positivity) (sub_nonneg.mpr hq.le))))
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact (h3 i).trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK (h3 i)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
