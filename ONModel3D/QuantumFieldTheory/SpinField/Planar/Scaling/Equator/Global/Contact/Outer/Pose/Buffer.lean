module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice.Transport

/-! An exterior weak limit needs to be localized only in a strictly
larger region. Two intermediate parameters supply both margins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Critical Filter MeasureTheory UniqueCFT.Entropy
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery
open Recovery.Plane Recovery.Plane.Contact Recovery.Plane.Transport Recovery.Strong
open Recovery.Plane.Footprint (planeLift J square)
open NonGaussian (betaChi)
open scoped Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {F : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (R : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field F z (a n)))

def BufferedLimit (D E : Set ℂ) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → ∀ (C : ℝ), 0 < C →
      ∀ (W : ℕ → Ω → ℝ), (∀ n, Measurable[sampledInformation (a (k n)) D] (W n)) → (∀ n σ, |W n σ| ≤ C) →
        ∀ (f : ℕ → Lp ℝ 2 ρ), (∀ n, ⇑(f n) =ᵐ[ρ] W n ∘ π (k n)) →
        ∀ y, (∀ x : Lp ℝ 2 μ.toMeasure,
          Tendsto (fun n => ⟪embed R.field x,f n⟫) atTop (𝓝 ⟪x,y⟫)) →
            y ∈ closure (inside R E)

variable
    (hν : IsFreeBoundaryState betaChi ν) (hF : IsRawField F) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν F z (a n)) atTop (𝓝 μ)) (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {S T : Finset ℂ} {r q t : ℝ} {e : ℕ → ℝ}
    {p : ℕ → Sweep.Site → ℂ} {A : Fin 6 → ℕ → Set Sweep.Site}

include hν hF ha hl hn in
theorem buffered_transport (hr : 0 < r) (hq : 0 < q) (he : Tendsto e atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, ∀ x, dist (p n x) (planePosition (a n) x) ≤ e n)
    (hA : ∀ᶠ n in atTop, ∀ i : Fin 6,
      p n ⁻¹' collarRegion S T r q i t ⊆ A i n ∧ A i n ⊆ p n ⁻¹' closure (collarRegion S T r q i t))
    (ht : ∀ i : Fin 6, t ∉ exceptional μ (collarRegion S T r q i))
    (hlo : ∀ D, IsOpen D → InnerReach R D)
    (hhi : ∀ i : Fin 6, ∀ u > t, ∃ v ∈ Set.Ioo t u,
      BufferedLimit R (collarRegion S T r q i v) (collarRegion S T r q i u)) :
    ∀ i : Fin 6, Transports ρ ν.toMeasure μ π G
      (fun n => Cell.information (Scaling.Equator.Plane.place '' A i n))
      (J μ (collarRegion S T r q i t)) := by
  intro i
  refine Recovery.Plane.Contact.transport R hν hF ha hl hn (fun _ => Cell.information_le _) (ht i)
    (fun s _ => collarRegion_open S T r q i s) ?_ ?_
  · intro s hs c δ hδ hc x hx hb
    have hle := eventually_collar_information hr hq hs (lt_add_of_pos_right t zero_lt_one) he hp hA
    exact reached_of_eventually_le R.field _ _
      (hle.mono fun n h => MeasurableSpace.comap_mono ((h i).1))
      (hlo _ (collarRegion_open S T r q i s) c δ hδ hc x hx hb)
  intro u hu k hk C hC W hW hb f hf y hw
  obtain ⟨v,hv,hv'⟩ := hhi i u hu
  have hle := eventually_collar_information hr hq (sub_lt_self t zero_lt_one) hv.1 he hp hA
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hk.tendsto_atTop.eventually (hle.mono fun n h => (h i).2))
  have hm : StrictMono (fun j => k (j+N)) := fun _ _ h => hk (Nat.add_lt_add_right h N)
  exact hv' _ hm C hC (fun n => W (n+N))
    (fun n => (hW (n+N)).mono (hN _ (Nat.le_add_left N n)) le_rfl)
    (fun n => hb (n+N)) (fun n => f (n+N)) (fun n => hf (n+N)) y
    (fun x => (hw x).comp (tendsto_add_atTop_nat N))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
