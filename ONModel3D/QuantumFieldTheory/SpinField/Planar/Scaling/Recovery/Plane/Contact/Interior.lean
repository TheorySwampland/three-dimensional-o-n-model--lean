module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Interior.Ultrafilter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Interior.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice.Transport

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Critical Filter MeasureTheory Scaling Set Strong Transport
open Footprint (planeLift square)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {F : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (R : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field F z (a n)))

/-- Strong recovery in a fixed enlargement of each rectangular germ
along every free ultrafilter on the mesh indices. -/
def Interior.Expands : Prop :=
  ∀ (u v : ℂ), u.re ≤ v.re → u.im ≤ v.im → ∀ d : ℝ, 0 < d →
    ∀ x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' Local.rectangle u v)) 2 μ.toMeasure,
      (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) →
      ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
        ∃ y : ℕ → Lp ℝ 2 ρ,
          (∀ n, y n ∈ lpMeas ℝ ℝ
            ((Cell.information (Hole.Reduce.center (a n) u v d)).comap (π n)) 2 ρ) ∧
          Tendsto y U (𝓝 (embed R.field x))

/-- The original lattice sites in any open window recover its closed
square germs along the full mesh sequence. -/
theorem interior (h : Interior.Expands R) {E : Set ℂ} (hE : IsOpen E) :
    ∀ c δ, 0 < δ → square c δ ⊆ E →
      ∀ x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' square c δ)) 2 μ.toMeasure,
        (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) → x ∈ reached R.field (fun n =>
          pulled_le (R.mesh n) (Cell.information_le (Equator.Plane.place ''
            (planePosition (a n) ⁻¹' E)))) := by
  intro c δ hδ hc x hx hb
  obtain ⟨u,v,hu,hv,he,d,hd,hs⟩ := Interior.square_margin hδ hE hc
  rw [← he] at hx
  apply Interior.approximate (fun n => record ρ
    (pulled_le (R.mesh n) (Cell.information_le (Equator.Plane.place ''
      (planePosition (a n) ⁻¹' E))))) (embed R.field x)
  intro U hU
  obtain ⟨y,hy,ht⟩ := h u v hu hv d hd x hx hb U hU
  refine ⟨y,fun n => lpMeas_mono ρ (MeasurableSpace.comap_mono ?_) (hy n),ht⟩
  simp only [Cell.information_eq]
  exact StatisticalMechanics.CenterPlane.observed_mono (Interior.center_subset (a n) hs)

/-- Interior recovery supplies the lower approximation premise for each
of the six exact collar records. -/
theorem collar_interior (h : Interior.Expands R) (S T : Finset ℂ) (r q : ℝ) (i : Fin 6) {t : ℝ} :
    ∀ s < t, ∀ c δ, 0 < δ → square c δ ⊆ collarRegion S T r q i s →
      ∀ x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' square c δ)) 2 μ.toMeasure,
        (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) → x ∈ reached R.field (fun n =>
          pulled_le (R.mesh n) (Cell.information_le (Equator.Plane.place ''
            (planePosition (a n) ⁻¹' collarRegion S T r q i s)))) :=
  fun s _ => interior R h (collarRegion_open S T r q i s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
