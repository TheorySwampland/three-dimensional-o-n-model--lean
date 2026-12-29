module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Countable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Prediction

/-! The two geometric approximations used for a moving planar record:
closed interior squares and separated exterior pieces. The equality
of projections is deduced at regular parameters of the magnetic law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Critical Scaling Filter MeasureTheory Transport Strong Set
open NonGaussian (betaChi)
open Footprint (planeLift patchGerm completed completed_le le_completed small)
open Local (rectangle neighborhood)
open Strong.Magnetic (info info_le)
open scoped Topology RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

open Footprint (J J_le square)
open UniqueCFT.Entropy.Kosaki (GermLocality GermRecovery)
local notation "Ω" => SpinConfiguration 2

variable {D : ℕ → MeasurableSpace Ω} (hd : ∀ n, D n ≤ inferInstanceAs (MeasurableSpace Ω))
    {E : ℝ → Set ℂ} {t : ℝ}

/-- Approximability by limit readings of finite separated families,
with all pieces in one relatively compact subregion. -/
def inside (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (E : Set ℂ) : Set (Lp ℝ 2 μ.toMeasure) :=
  {y | ∃ V, IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ E ∧
    ∀ δ > 0, y ∈ closure (pieces r V δ)}

include hν hS ha hl hn in
theorem inside_le (E : Set ℂ) :
    closure (inside r E) ⊆ (record μ.toMeasure (J_le μ E) : Set (Lp ℝ 2 μ.toMeasure)) := by
  apply closure_minimal _ (isClosed_aestronglyMeasurable (J_le μ E))
  rintro _ ⟨V,hv,hc,he,hy⟩
  exact pieces_footprint r hν hS ha hl hn hv hc he hy

include hν hS ha hl hn in
theorem exterior {E : Set ℂ}
    (h : ∀ k : ℕ → ℕ, StrictMono k → ∀ (C : ℝ), 0 < C →
      ∀ (W : ℕ → Ω → ℝ), (∀ n, Measurable[D (k n)] (W n)) →
        (∀ n σ, |W n σ| ≤ C) →
        ∀ (f : ℕ → Lp ℝ 2 ρ), (∀ n, ⇑(f n) =ᵐ[ρ] W n ∘ π (k n)) →
        ∀ y, (∀ x : Lp ℝ 2 μ.toMeasure,
          Tendsto (fun n => ⟪embed r.field x,f n⟫) atTop (𝓝 ⟪x,y⟫)) →
            y ∈ closure (inside r E)) :
    GermLocality (embed r.field) (record μ.toMeasure (J_le μ E))
      (fun n => record ρ (pulled_le (r.mesh n) (hd n))) (Transport.tests μ) := by
  intro x hx k hk y hw
  obtain ⟨X,hX,he⟩ := hx
  obtain ⟨C,hc,hb⟩ := hX.bounded
  have hx' : ∀ᵐ ξ ∂ρ, |embed r.field x ξ| ≤ C :=
    (embedded r.field he).mono fun ξ hξ => by rw [hξ,← Real.norm_eq_abs]; exact hb _
  choose W hW hB hE using fun n =>
    bounded_realization (r.mesh (k n)) (hd (k n)) hc.le hx'
  exact inside_le r hν hS ha hl hn E
    (h k hk C hc W hW hB _ hE y hw)

include hν hS ha hl hn in
theorem transport (ht : t ∉ exceptional μ E) (ho : ∀ s < t, IsOpen (E s))
    (hlo : ∀ s < t, ∀ c δ, 0 < δ → square c δ ⊆ E s →
      ∀ x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' square c δ)) 2 μ.toMeasure,
        (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) →
          x ∈ reached r.field (fun n => pulled_le (r.mesh n) (hd n)))
    (hhi : ∀ s > t, ∀ k : ℕ → ℕ, StrictMono k → ∀ (C : ℝ), 0 < C →
      ∀ (W : ℕ → Ω → ℝ), (∀ n, Measurable[D (k n)] (W n)) →
        (∀ n σ, |W n σ| ≤ C) →
        ∀ (f : ℕ → Lp ℝ 2 ρ), (∀ n, ⇑(f n) =ᵐ[ρ] W n ∘ π (k n)) →
        ∀ y, (∀ x : Lp ℝ 2 μ.toMeasure,
          Tendsto (fun n => ⟪embed r.field x,f n⟫) atTop (𝓝 ⟪x,y⟫)) →
            y ∈ closure (inside r (E s))) :
    Transports ρ ν.toMeasure μ π G D (J μ (E t)) := by
  let _ := real_separable μ
  have hc : ∀ x, ContinuousAt (fun s => (window μ E s).starProjection x) t :=
    Classical.byContradiction ht
  refine r.transports (J := ⟨_,J_le μ (E t)⟩) hd ?_
  exact sandwich (P := window μ E) (Transport.total μ) hc
    (fun s hs => recover_interior r.field _ (ho s hs) (hlo s hs))
    (fun s hs => exterior r hν hS ha hl hn hd (hhi s hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
