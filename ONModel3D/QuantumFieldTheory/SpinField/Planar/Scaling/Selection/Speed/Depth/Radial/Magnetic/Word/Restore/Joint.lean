module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Second

/-! Apply the measured survey theorem with individual pair normalizations and one common pullback for all test functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference MeasureTheory Filter Finset
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index referenceMass shell thickness)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Meet.Weight (start)
open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)
open scoped Classical Topology


open Chain.Scale.Report.Gain
open Meet.Mixing (mean)
open Survey (panel sites Fibers Record observedAt)

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {ν : Measure Ω}
    {μ : Measure Ξ} [IsFiniteMeasure μ] {π : Ξ → Ω}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b j : ℕ} {K : Channel b A} {Y : Signal.Mark → ℕ × Finset Site} {w : List Signal.Mark}
    {m : Fin 2 → A → ℝ} {p : Letters A} {o : Ξ → Record Y w A} {u : Index w → ℝ}
    {f q : Index w → Ω → ℝ} {O : Index w → MeasurableSpace Ξ} {d κ θ B D c δ : ℝ}

set_option maxHeartbeats 850000 in
theorem joint (hπ : MeasurePreserving π μ ν)
    (h : Fibers K Y m w p μ o (fun i => f i ∘ π) u d)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, (Real.sqrt (u i))⁻¹ ≤ Real.exp (κ*j)) (hk : 0 ≤ κ)
    (hr : Meet.Marker.Ring μ (observedAt Y w o) O (fun i => f i ∘ π) 1 δ)
    (hb : 1 ≤ B) (hd : 0 ≤ D) (hc : 0 ≤ c) (hl : w.length ≤ j)
    (hj : 1 ≤ (j:ℝ)) (hδ : δ ≤ Real.exp (-2*θ*(j:ℝ)^3)) (hj' : 2*κ+c+1 ≤ θ*j)
    (he : ∀ i, Second ν (normalized u f i - q i) (D*Real.exp (-c*j)))
    (hs : ∀ S, Second ν (word S (normalized u f)) (B ^ S.card))
    (hm : ∀ T, ∀ i ∉ T, Second ν (rest univ T i (normalized u f) q)
      (B ^ ((univ : Finset (Index w)).erase i).card)) :
    let Z := panel K Y m w
    Z.Positive (mean p Z.sites) ∧
      Z.Restores (mean p Z.sites) (∫ x, word univ q x ∂ν) j B D c := by
  have ht := Joining.Division.pull hπ (word_measurable he hs univ)
  rw [← ht]
  exact h.physical (q := fun i => q i ∘ π) hu hv hk hr hb hd hc hl hj hδ hj'
    (fun i => by have hi := second hπ (he i); exact hi)
    (fun S => by have hS := second hπ (hs S); exact hS)
    (fun T i hi => by have hT := second_rest hπ (hm T i hi); exact hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
