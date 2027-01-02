module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price.Fibers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Second

/-! Preserve the single charge when pulling the complete word and its partial replacements to the survey experiment. -/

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

variable {f q : Index w → Ω → ℝ} [IsProbabilityMeasure ν]

private theorem enlarged {I : Type} {f : I → Ω → ℝ} (hE : 1 ≤ E)
    (hs : ∀ S, Second ν (word S f) E) (S : Finset I) :
    Second ν (word S f) (E^S.card) := by
  by_cases h : S = ∅
  · rw [h,show word ∅ f = fun _ => (1:ℝ) from funext fun _ => prod_empty]
    exact ⟨memLp_const _,by simp⟩
  exact Meet.Calibration.enlarge (hs S) (zero_le_one.trans hE)
    (le_self_pow₀ hE (card_ne_zero.mpr (ne_empty_iff_nonempty.mp h)))

set_option maxHeartbeats 1300000 in
theorem joint (hπ : MeasurePreserving π μ ν)
    (h : Fibers K Y m w p μ o (fun i => f i ∘ π) u d)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, (Real.sqrt (u i))⁻¹ ≤ Real.exp (κ*j)) (hk : 0 ≤ κ)
    (hr : Meet.Marker.Ring μ (observedAt Y w o) O (fun i => f i ∘ π) 1 δ)
    (hb : 1 ≤ B) (hE : 1 ≤ E) (hd : 0 ≤ D) (hc : 0 ≤ c) (hl : w.length ≤ j)
    (hj : 1 ≤ (j:ℝ)) (hδ : δ ≤ Real.exp (-2*θ*(j:ℝ)^3)) (hj' : 2*κ+c+1 ≤ θ*j)
    (hη : 0 ≤ η) (hη' : η*E ≤ D * Real.exp (-c*j))
    (he : ∀ i, Second ν (normalized u f i - q i) η)
    (hs : ∀ S, Second ν (word S (normalized u f)) E)
    (hm : ∀ T, ∀ i ∉ T, Second ν (rest univ T i (normalized u f) q) E) :
    let T := panel K Y m w
    let P := mean p T.sites
    T.Positive P ∧ T.Priced P (∫ x, word univ q x ∂ν) j B D c E := by
  have ht := Joining.Division.pull hπ (word_measurable he (enlarged hE hs) univ)
  rw [← ht]
  exact fibers (q := fun i => q i ∘ π) h hu hv hk hr hb hE hd hc hl hj hδ hj' hη hη'
    (fun i => by have h' := second hπ (he i); exact h')
    (by have h' := second hπ (hs univ); exact h')
    (fun T i hi => by have h' := second_rest hπ (hm T i hi); exact h')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price
end
