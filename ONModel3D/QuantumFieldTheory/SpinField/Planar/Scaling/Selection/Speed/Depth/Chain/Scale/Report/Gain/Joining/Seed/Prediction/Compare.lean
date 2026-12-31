module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Census
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A shield on a continuous sample bounds the change of a clipped
local reading when more of a finite record is disclosed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Filter Finset MeasureTheory
open Shield Shield.Frontier
open Stress.Fixed.Gap.Report (Test)
open scoped Classical

variable {Ω X A T Y : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} {a : Ω → A}
    {g f : Ω → ℝ} {M E δ : ℝ}

private theorem compare_upper [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : Compare μ ν a E) (hM : 0 < M) (hf : Test f M) (ha : Reads a f) :
    (∫ ω, f ω ∂μ) - (∫ ω, f ω ∂ν) ≤ 2*M*E := by
  let u (ω : Ω) := (M + f ω) / (2*M)
  have hm : 0 < 2*M := by positivity
  have hu : Bounded u := by
    refine ⟨(measurable_const.add hf.1).div_const _,fun x => div_nonneg ?_ hm.le,
      fun x => (div_le_iff₀ hm).mpr ?_⟩
    · linarith only [(abs_le.mp (hf.2 x)).1]
    · linarith only [(abs_le.mp (hf.2 x)).2]
  have h := hc u hu (fun x y he => by unfold u; rw [ha x y he])
  have he (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
      (∫ ω, u ω ∂ρ) = (M + ∫ ω, f ω ∂ρ)/(2*M) := by
    unfold u
    rw [integral_div,integral_add (integrable_const M) (hf.integrable _)]
    simp
  rw [he,he,← sub_le_iff_le_add',← sub_div,div_le_iff₀ hm] at h
  linarith only [h]

theorem compare_abs [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : Compare μ ν a E) (hM : 0 < M) (hf : Test f M) (ha : Reads a f) :
    |(∫ ω, f ω ∂μ) - (∫ ω, f ω ∂ν)| ≤ 2*M*E := by
  refine abs_le.mpr ⟨?_,compare_upper hc hM hf ha⟩
  have h := compare_upper hc hM hf.neg (fun x y he => congrArg Neg.neg (ha x y he))
  rw [integral_neg,integral_neg] at h
  linarith only [h]

variable [Fintype X] {r : Ω → X} {p : X → ℝ} {b : X → Y}
    {P : Finset (Finset T)} {J : T → Ω → ℝ}

theorem prob (h : Display μ r p) (b : X → Y) {x : X} (hx : 0 < p x) :
    IsProbabilityMeasure (slice μ r b (b x)) := by
  have hm := h.slice_one b hx
  rw [integral_const,smul_eq_mul,mul_one] at hm
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp hm⟩

variable [IsProbabilityMeasure μ]

theorem discrepancy (h : Display μ r p) (hj : ∀ i, Bounded (J i))
    (hc : ∀ x, 0 < p x → Cross (slice μ r id x) (slice μ r b (b x)) a δ P J)
    (hM : 0 < M) (hf : Test f M) (ha : Reads a f) :
    ∑ x, p x * |(∫ ω, f ω ∂slice μ r id x) - (∫ ω, f ω ∂slice μ r b (b x))| ≤
      2*M*(δ + 2*(∫ ω, alarm P J ω ∂μ)) := by
  let cost {Z : Type} (c : X → Z) (x : X) := ∫ ω, alarm P J ω ∂slice μ r c (c x)
  have hb {Z : Type} (c : X → Z) : ∑ x, p x * cost c x ≤ ∫ ω, alarm P J ω ∂μ :=
    h.average c (bounded_alarm hj _)
  calc
    _ ≤ ∑ x, p x * (2*M*(δ + cost id x + cost b x)) := by
      refine sum_le_sum fun x _ => ?_
      rcases (h.nonneg x).eq_or_lt with hx|hx
      · rw [← hx,zero_mul,zero_mul]
      have : IsProbabilityMeasure (slice μ r id x) := prob h id hx
      have : IsProbabilityMeasure (slice μ r b (b x)) := prob h b hx
      exact mul_le_mul_of_nonneg_left (compare_abs (hc x hx) hM hf ha) hx.le
    _ = 2*M*((∑ x, p x)*δ + (∑ x, p x*cost id x) + ∑ x, p x*cost b x) := by
      rw [sum_mul,← sum_add_distrib,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := by
      rw [h.normal]
      exact mul_le_mul_of_nonneg_left (by linarith only [hb id,hb b]) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
