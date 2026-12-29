module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Window

/-! Readings on exact samples of the six regions determine the same
projection transport for every sample satisfying the collar comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Critical Scaling Filter MeasureTheory Transport Strong Set Metric UniqueCFT.Entropy
open Footprint (planeLift J square)
open NonGaussian (betaChi)
open scoped Topology RealInnerProductSpace

private theorem reached_of_eventually_le {Ξ Ω : Type*} [mΞ : MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ρ : Measure Ξ} {ν : Measure Ω} {G : Ξ → Ω} (hG : MeasurePreserving G ρ ν)
    {D E : ℕ → MeasurableSpace Ξ} (hd : ∀ n, D n ≤ mΞ) (he : ∀ n, E n ≤ mΞ)
    (h : ∀ᶠ n in atTop, D n ≤ E n) : reached hG hd ≤ reached hG he := by
  classical
  rintro x ⟨v,hv,ht⟩
  let w n := if D n ≤ E n then v n else 0
  refine ⟨w,fun n => ?_,ht.congr' (h.mono fun n hn => by simp [w,hn])⟩
  by_cases hn : D n ≤ E n
  · simpa [w,hn] using UniqueCFT.Entropy.Kosaki.lpMeas_mono ρ hn (hv n)
  simp [w,hn]

/-- Observe the original time-zero sites whose exact positions lie in the window. -/
abbrev sampledInformation (a : Spacing) (E : Set ℂ) :=
  Cell.information (Equator.Plane.place '' (planePosition a ⁻¹' E))

local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {F : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (R : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field F z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hF : IsRawField F) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν F z (a n)) atTop (𝓝 μ)) (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {S T : Finset ℂ} {r q t : ℝ} {e : ℕ → ℝ}
    {p : ℕ → Sweep.Site → ℂ} {A : Fin 6 → ℕ → Set Sweep.Site}

include hν hF ha hl hn in
theorem collar_transport (hr : 0 < r) (hq : 0 < q) (he : Tendsto e atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, ∀ x, dist (p n x) (planePosition (a n) x) ≤ e n)
    (hA : ∀ᶠ n in atTop, ∀ i : Fin 6,
      p n ⁻¹' collarRegion S T r q i t ⊆ A i n ∧ A i n ⊆ p n ⁻¹' closure (collarRegion S T r q i t))
    (i : Fin 6) (ht : t ∉ exceptional μ (collarRegion S T r q i))
    (hlo : ∀ s < t, ∀ c δ, 0 < δ → square c δ ⊆ collarRegion S T r q i s →
      ∀ x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' square c δ)) 2 μ.toMeasure,
        (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) → x ∈ reached R.field (fun n =>
          pulled_le (R.mesh n) (Cell.information_le (Equator.Plane.place ''
            (planePosition (a n) ⁻¹' collarRegion S T r q i s)))))
    (hhi : ∀ u > t, ∀ k : ℕ → ℕ, StrictMono k → ∀ (C : ℝ), 0 < C →
      ∀ (W : ℕ → Ω → ℝ), (∀ n, Measurable[sampledInformation (a (k n))
        (collarRegion S T r q i u)] (W n)) → (∀ n σ, |W n σ| ≤ C) →
        ∀ (f : ℕ → Lp ℝ 2 ρ), (∀ n, ⇑(f n) =ᵐ[ρ] W n ∘ π (k n)) →
        ∀ y, (∀ x : Lp ℝ 2 μ.toMeasure,
          Tendsto (fun n => ⟪embed R.field x,f n⟫) atTop (𝓝 ⟪x,y⟫)) →
            y ∈ closure (inside R (collarRegion S T r q i u))) :
    Transports ρ ν.toMeasure μ π G (fun n => Cell.information (Equator.Plane.place '' A i n))
      (J μ (collarRegion S T r q i t)) := by
  refine transport R hν hF ha hl hn (fun _ => Cell.information_le _) ht
    (fun s _ => collarRegion_open S T r q i s) ?_ ?_
  · intro s hs c δ hδ hc x hx hb
    have hle := eventually_collar_information hr hq hs (lt_add_of_pos_right t zero_lt_one) he hp hA
    exact reached_of_eventually_le R.field _ _
      (hle.mono fun n h => MeasurableSpace.comap_mono ((h i).1)) (hlo s hs c δ hδ hc x hx hb)
  intro u hu k hk C hC W hW hb f hf y hw
  have hle := eventually_collar_information hr hq (sub_lt_self t zero_lt_one) hu he hp hA
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hk.tendsto_atTop.eventually (hle.mono fun n h => (h i).2))
  let k' (j : ℕ) := k (j+N)
  have hk' : StrictMono k' := fun _ _ h => hk (Nat.add_lt_add_right h N)
  exact hhi u hu k' hk' C hC (fun n => W (n+N))
    (fun n => (hW (n+N)).mono (hN _ (Nat.le_add_left N n)) le_rfl)
    (fun n => hb (n+N)) (fun n => f (n+N)) (fun n => hf (n+N)) y
    (fun x => (hw x).comp (tendsto_add_atTop_nat N))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
