module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Fiber

/-! The real endpoint bound on the complete survey follows from
one joint realization of the marks, true forecasts and point
representatives. The pair used in each leg is its own. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)

open MeasureTheory Real
open Meet.Mixing (mean)
open scoped ENNReal
variable [MeasurableSpace A] [MeasurableSingletonClass A] (p : Letters A)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {o : Ω → Record Y w A} {u : Index w → ℝ} {f : Index w → Ω → ℝ} {d : ℝ}
local notation "V" => sites K Y w
local notation "T" => panel K Y m w
local notation "P" => mean p V

open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)

variable {K Y m w p} [IsFiniteMeasure μ] {O : Index w → MeasurableSpace Ω}
    {q : Index w → Ω → ℝ} {J : ℕ} {κ θ B D c δ : ℝ}

set_option maxHeartbeats 750000 in
theorem Fibers.physical (h : Fibers K Y m w p μ o f u d)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, (√(u i))⁻¹ ≤ exp (κ*J)) (hk : 0 ≤ κ)
    (hr : Meet.Marker.Ring μ (observedAt Y w o) O f 1 δ)
    (hb : 1 ≤ B) (hd : 0 ≤ D) (hc : 0 ≤ c) (hl : w.length ≤ J)
    (hj : 1 ≤ (J:ℝ)) (hδ : δ ≤ exp (-2*θ*(J:ℝ)^3)) (hj' : 2*κ+c+1 ≤ θ*J)
    (he : ∀ i, Second μ (normalized u f i - q i) (D*exp (-c*J)))
    (hs : ∀ S, Second μ (word S (normalized u f)) (B ^ S.card))
    (hm : ∀ A, ∀ i ∉ A, Second μ (rest univ A i (normalized u f) q)
      (B ^ ((univ : Finset (Index w)).erase i).card)) :
    (T).Positive P ∧ (T).Restores P (∫ x, word univ q x ∂μ) J B D c := by
  have hp := h.positive hu
  refine ⟨hp,frozen_restore T P hp ?_⟩
  let : DecidableEq (frozen T P hp).I := inferInstanceAs (DecidableEq (Index w))
  have h₁ := (h.observation hp hu).read hr (fun i _ => sqrt_pos.mpr (hu i))
  have h₂ := Meet.Calibration.ring hr (Real.one_le_exp_iff.mpr (mul_nonneg hk (Nat.cast_nonneg J))) hv
  have h₃ := Meet.Calibration.thickness hk hc hj hj' hδ
  have h₄ : (frozen T P hp).legs.card ≤ J := (panel_card K Y m w).trans_le hl
  refine (h.record hp).restore (Ψ := q) h₁ h₂ hb hd hc h₄ hj le_rfl h₃ hj'
    (mul_nonneg hd (exp_pos _).le) le_rfl (fun i _ => he i)
    (fun S _ => hs S) ?_
  intro A _ i _ hi
  exact hm A i hi

theorem Fibers.calibrated {α β ℓ ℓ₀ σ H L Δ E : ℝ} {r : Index w → ℝ}
    (h : Fibers K Y m w p μ o f u d)
    (hready : Meet.Calibration.Ready J α β σ ℓ₀ H L θ) (hl : ℓ₀ ≤ ℓ)
    (hd : 1 ≤ 2*E) (hℓ : 1 ≤ ℓ*E) (hb : 1 ≤ B) (hn : w.length ≤ J)
    (hr : Meet.Marker.Ring μ (observedAt Y w o) O f 1 δ)
    (hδ : δ ≤ exp (-2*θ*(J:ℝ)^3))
    (hg : ∀ i, Meet.Calibration.Band J (r i) α β)
    (he : ∀ i, Meet.Calibration.Leg μ (f i) (q i) (u i) (r i) ℓ Δ σ H L)
    (hm : Meet.Calibration.Mixed μ univ r Δ f q B) :
    (T).Positive P ∧ (T).Restores P (∫ x, word univ q x ∂μ) J (2*E*B)
      (Meet.Calibration.legCost H L) (α*σ) := by
  have hu (i) : 0 < u i := sqrt_pos.mp
    ((he i).pair.ratio ((hready.2.2 ℓ hl).relative (hg i))).positive
  have hp := h.positive hu
  refine ⟨hp,frozen_restore T P hp ?_⟩
  let : Fintype (frozen T P hp).I := inferInstanceAs (Fintype (Index w))
  let : DecidableEq (frozen T P hp).I := inferInstanceAs (DecidableEq (Index w))
  exact Meet.Calibration.restore hready hl hd hℓ hb ((panel_card K Y m w).trans_le hn)
    (h.record hp) (h.observation hp hu) hr hδ hg he hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
