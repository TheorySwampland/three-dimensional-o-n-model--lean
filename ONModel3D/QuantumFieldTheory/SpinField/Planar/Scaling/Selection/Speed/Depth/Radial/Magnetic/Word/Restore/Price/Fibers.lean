module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price.Record

/-! Identify the priced whole-word estimate with the ordinary scores in the frozen survey table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price

open Filter Finset Reference MeasureTheory
open Meet.Marker (Second word rest)
open Meet.Mixing (mean)
open Meet.Calibration (normalized)
open Survey (Index Fibers Record observedAt panel sites frozen frozen_score fixedTest
  fixed_positive fixed_graded)
open Chain.Scale.Report.Gain
open scoped Classical

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {ν : Measure Ω}
    {μ : Measure Ξ} [IsFiniteMeasure μ] {π : Ξ → Ω}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b j : ℕ} {K : Channel b A} {Y : Signal.Mark → ℕ × Finset Site} {w : List Signal.Mark}
    {m : Fin 2 → A → ℝ} {p : Letters A} {o : Ξ → Record Y w A} {u : Index w → ℝ}
    {O : Index w → MeasurableSpace Ξ} {d κ θ B D c δ E η : ℝ}

variable {f q : Index w → Ξ → ℝ}

local notation "T" => panel K Y m w
local notation "P" => mean p (sites K Y w)

set_option maxHeartbeats 1100000 in
theorem fibers (h : Fibers K Y m w p μ o f u d)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, (Real.sqrt (u i))⁻¹ ≤ Real.exp (κ*j)) (hk : 0 ≤ κ)
    (hr : Meet.Marker.Ring μ (observedAt Y w o) O f 1 δ)
    (hb : 1 ≤ B) (hE : 1 ≤ E) (hd : 0 ≤ D) (hc : 0 ≤ c) (hl : w.length ≤ j)
    (hj : 1 ≤ (j:ℝ)) (hδ : δ ≤ Real.exp (-2*θ*(j:ℝ)^3)) (hj' : 2*κ+c+1 ≤ θ*j)
    (hη : 0 ≤ η) (hη' : η*E ≤ D * Real.exp (-c*j))
    (he : ∀ i, Second μ (normalized u f i - q i) η)
    (hs : Second μ (word univ (normalized u f)) E)
    (hm : ∀ S, ∀ i ∉ S, Second μ (rest univ S i (normalized u f) q) E) :
    (T).Positive P ∧ (T).Priced P (∫ x, word univ q x ∂μ) j B D c E := by
  have hp : (T).Positive P := h.positive hu
  let : DecidableEq (frozen T P hp).I := inferInstanceAs (DecidableEq (Index w))
  have h₁ := (h.observation hp hu).read hr (fun i _ => Real.sqrt_pos.mpr (hu i))
  have h₂ := Meet.Calibration.ring hr (Real.one_le_exp_iff.mpr (mul_nonneg hk (Nat.cast_nonneg j))) hv
  have h₃ := Meet.Calibration.thickness hk hc hj hj' hδ
  have h₄ : (frozen T P hp).legs.card ≤ j := (Survey.panel_card K Y m w).trans_le hl
  obtain ⟨h₅,h₆⟩ := record (t := frozen T P hp) (Ψ := q) (V := normalized u f) (h.record hp) h₁ h₂ hb hE hd hc h₄ hj le_rfl h₃
    hj' hη hη' (fun i _ => he i) hs (fun A _ i _ hi => hm A i hi)
  refine ⟨hp,?_,?_⟩
  · change (∑ o ∈ (T).atoms, (P) ((T).joint o) *
        (∏ i ∈ (T).legs, ((frozen T P hp).leg o i).F)^2) ≤
      ((2*B)^(T).legs.card*E)^2 at h₅
    refine le_trans (le_of_eq ?_) h₅
    refine sum_congr rfl fun o _ => congrArg ((P) ((T).joint o) * ·) (congrArg (·^2) ?_)
    exact prod_congr rfl fun i _ => (frozen_score T P hp o i).symm
  rw [← (T).end_total (fixedTest T P) P (fixed_graded T P) (fixed_positive T P hp) hp 0]
  exact h₆

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price
end
