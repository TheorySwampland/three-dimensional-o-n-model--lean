module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice.Transport

/-! The two local requirements on exact lattice samples. The inner
test is a compact square. The outer test uses all bounded readings. -/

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

def InnerReach (D : Set ℂ) : Prop :=
  ∀ c δ, 0 < δ → square c δ ⊆ D →
      ∀ x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' square c δ)) 2 μ.toMeasure,
        (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) → x ∈ reached R.field (fun n =>
          pulled_le (R.mesh n) (Cell.information_le (Scaling.Equator.Plane.place ''
            (planePosition (a n) ⁻¹' D))))

def OuterLimit (D : Set ℂ) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → ∀ (C : ℝ), 0 < C →
      ∀ (W : ℕ → Ω → ℝ), (∀ n, Measurable[sampledInformation (a (k n)) D] (W n)) → (∀ n σ, |W n σ| ≤ C) →
        ∀ (f : ℕ → Lp ℝ 2 ρ), (∀ n, ⇑(f n) =ᵐ[ρ] W n ∘ π (k n)) →
        ∀ y, (∀ x : Lp ℝ 2 μ.toMeasure,
          Tendsto (fun n => ⟪embed R.field x,f n⟫) atTop (𝓝 ⟪x,y⟫)) →
            y ∈ closure (inside R D)

variable
    (hν : IsFreeBoundaryState betaChi ν) (hF : IsRawField F) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν F z (a n)) atTop (𝓝 μ)) (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {S T : Finset ℂ} {r q t : ℝ} {e : ℕ → ℝ}
    {p : ℕ → Sweep.Site → ℂ} {A : Fin 6 → ℕ → Set Sweep.Site}

include hν hF ha hl hn in
theorem transport_all (hr : 0 < r) (hq : 0 < q) (he : Tendsto e atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, ∀ x, dist (p n x) (planePosition (a n) x) ≤ e n)
    (hA : ∀ᶠ n in atTop, ∀ i : Fin 6,
      p n ⁻¹' collarRegion S T r q i t ⊆ A i n ∧ A i n ⊆ p n ⁻¹' closure (collarRegion S T r q i t))
    (ht : ∀ i : Fin 6, t ∉ exceptional μ (collarRegion S T r q i))
    (hlo : ∀ D, IsOpen D → InnerReach R D)
    (hhi : ∀ i : Fin 6, ∀ u > t, OuterLimit R (collarRegion S T r q i u)) :
    ∀ i : Fin 6, Transports ρ ν.toMeasure μ π G
      (fun n => Cell.information (Scaling.Equator.Plane.place '' A i n))
      (J μ (collarRegion S T r q i t)) :=
  fun i => collar_transport R hν hF ha hl hn hr hq he hp hA i (ht i)
    (fun s _ => hlo _ (collarRegion_open S T r q i s)) (hhi i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
