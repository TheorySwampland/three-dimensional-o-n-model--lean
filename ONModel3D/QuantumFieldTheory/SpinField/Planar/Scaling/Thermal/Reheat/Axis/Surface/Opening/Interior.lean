module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Interior

/-! Recovery on a rectangular patch gives the interior approximation
for each open window on the same varying-temperature coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Recovery
open Recovery.Strong
open Recovery.Plane.Transport
open Recovery.Plane.Footprint (planeLift square)
open Recovery.Plane.Contact (reached planePosition collarRegion collarRegion_open)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (R : Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))

/-- Strong recovery in a fixed enlargement of each rectangular germ
along every free ultrafilter on the mesh indices. -/
def Expands : Prop :=
  ∀ (u v : ℂ), u.re ≤ v.re → u.im ≤ v.im → ∀ d : ℝ, 0 < d →
    ∀ x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' Recovery.Plane.Local.rectangle u v)) 2 μ.toMeasure,
      (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) →
      ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
        ∃ y : ℕ → Lp ℝ 2 ρ,
          (∀ n, y n ∈ lpMeas ℝ ℝ
            ((Cell.information (Recovery.Plane.Hole.Reduce.center (a n) u v d)).comap (π n)) 2 ρ) ∧
          Tendsto y U (𝓝 (embed R.field x))

/-- The original lattice sites in any open window recover its closed
square germs along the full mesh sequence. -/
theorem interior (h : Expands R) {E : Set ℂ} (hE : IsOpen E) :
    ∀ c δ, 0 < δ → square c δ ⊆ E →
      ∀ x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' square c δ)) 2 μ.toMeasure,
        (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) → x ∈ reached R.field (fun n =>
          pulled_le (R.mesh n) (Cell.information_le (Equator.Plane.place ''
            (planePosition (a n) ⁻¹' E)))) := by
  intro c δ hδ hc x hx hb
  obtain ⟨u,v,hu,hv,he,d,hd,hs⟩ := Recovery.Plane.Contact.Interior.square_margin hδ hE hc
  rw [← he] at hx
  apply Recovery.Plane.Contact.Interior.approximate (fun n => record ρ
    (pulled_le (R.mesh n) (Cell.information_le (Equator.Plane.place ''
      (planePosition (a n) ⁻¹' E))))) (embed R.field x)
  intro U hU
  obtain ⟨y,hy,ht⟩ := h u v hu hv d hd x hx hb U hU
  refine ⟨y,fun n => lpMeas_mono ρ (MeasurableSpace.comap_mono ?_) (hy n),ht⟩
  simp only [Cell.information_eq]
  exact StatisticalMechanics.CenterPlane.observed_mono (Recovery.Plane.Contact.Interior.center_subset (a n) hs)

/-- Interior recovery supplies the lower approximation premise for each
of the six exact collar records. -/
theorem collar_interior (h : Expands R) (S T : Finset ℂ) (r q : ℝ) (i : Fin 6) {t : ℝ} :
    ∀ s < t, ∀ c δ, 0 < δ → square c δ ⊆ collarRegion S T r q i s →
      ∀ x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' square c δ)) 2 μ.toMeasure,
        (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) → x ∈ reached R.field (fun n =>
          pulled_le (R.mesh n) (Cell.information_le (Equator.Plane.place ''
            (planePosition (a n) ⁻¹' collarRegion S T r q i s)))) :=
  fun s _ => interior R h (collarRegion_open S T r q i s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening
end
