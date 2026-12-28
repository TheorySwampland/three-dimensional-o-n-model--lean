module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Deficit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The continuous two-ended passage in `reheat/orbit.md`. The
integral bound is required only on the orbit being followed. The
trace criterion is applied to an entire limiting orbit, after proving
the vanishing of its deficit at every time. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Infrared (cluster Extracts)
open Critical.Interaction (Scales)

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {s : ℕ → ℝ} {η : ℝ} {δ : FieldLaw 2 → ℝ}

/-- Angular inputs for a single physical orbit. At the ends only the
lower limit inequality and lower semicontinuity along each orbit are
needed. No convergence of a potential on the cluster set is assumed. -/
structure Angular (P : FieldLaw 2) (G : ℝ → ℝ) (δ : FieldLaw 2 → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ δ (flow P G t)
  finite : ∃ C : ℝ, ∀ a b : ℝ, a ≤ b →
    IntervalIntegrable (fun t => δ (flow P G t)) volume a b ∧
    (∫ t in a..b, δ (flow P G t)) ≤ C
  lower : ∀ (s : ℕ → ℝ) (Q : FieldLaw 2), Tendsto (fun i => |s i|) atTop atTop →
    HasFieldLimit atTop (flow P G ∘ s) Q →
    0 ≤ δ Q ∧ LowerSemicontinuous (fun t => δ (flow Q (profile Q) t)) ∧
    ∀ c < δ Q, ∀ᶠ i in atTop, c < δ (flow P G (s i))

theorem Angular.integrable (hd : Angular P G δ) : Integrable (fun t => δ (flow P G t)) := by
  obtain ⟨C, hC⟩ := hd.finite
  have hn (n : ℕ) := hC (-(n : ℝ)) n ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans
    (Nat.cast_nonneg n))
  refine integrable_of_intervalIntegral_norm_bounded C (fun n => (hn n).1.1)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop ?_
  exact Eventually.of_forall fun n => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hd.nonneg _)] using (hn n).2

/-- No upper bound on the rate at which logarithmic times escape is
needed. The two limits here are taken in the stated order. -/
theorem Orbit.flat (h : Orbit P G η) (hd : Angular P G δ)
    (hs : Tendsto (fun i => |s i|) atTop atTop)
    (hl : HasFieldLimit atTop (flow P G ∘ s) Q) :
    ∀ t : ℝ, δ (flow Q (profile Q) t) = 0 := by
  have he (t : ℝ) : Tendsto (fun i => |s i + t|) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hs.eventually_ge_atTop (b + |t|)] with i hi
    have ht := abs_add_le (s i + t) (-t)
    rw [add_neg_cancel_right, abs_neg] at ht
    exact le_of_add_le_add_right (hi.trans ht)
  have H (t : ℝ) := hd.lower (fun i => s i + t) _ (he t) (h.shift hl t)
  exact deficit_zero hd.integrable hd.nonneg hs (hd.lower _ _ hs hl).2.1
    (fun t => (H t).1) (fun t => (H t).2.2)

/-- The trace criterion is used only after all radii have attained
equality on the limiting orbit. -/
theorem Orbit.scales (h : Orbit P G η) (hd : Angular P G δ)
    (htrace : ∀ Y ∈ cluster P G, (∀ t, δ (flow Y (profile Y) t) = 0) →
      ∃ Δ : ℝ, Scales Y Δ) (hQ : Q ∈ cluster P G) :
    ∃ Δ : ℝ, Scales Q Δ ∧ 1 / 2 < Δ ∧ Δ < 3 / 4 := by
  obtain ⟨s, hs, hl⟩ := h.realize hQ
  obtain ⟨Δ, hΔ⟩ := htrace Q hQ (h.flat hd (tendsto_abs_atTop_atTop.comp hs) hl)
  exact ⟨Δ, hΔ, h.dimension hl hΔ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
