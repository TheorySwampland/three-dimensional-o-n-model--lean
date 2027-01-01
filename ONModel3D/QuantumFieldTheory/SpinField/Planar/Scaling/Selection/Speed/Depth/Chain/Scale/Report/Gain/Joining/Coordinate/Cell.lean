module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment

/-! Recover a spectral family from the data used to calibrate the
two colors. A separate uniform moment bound supplies all fourth
moments of the finite magnetic readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Equator.Rigid (normalizedKernel normalizedLaw)
open Network.Eliminate (low)
open Network.Flow.Cut (Combination)
open Spherical (labels Strong Weak CompactBound Fourth Arbitrary Motion)
open Spherical.Forecast (layer)

variable {I T : Type} {l : Filter I} {P : I → FieldLaw 2}
    {k : I → Kernel 2} {δ : I → ℝ} {S : Set I} {D : ℝ}

variable {H : I → Reference.Source} {ψ : RealTest}

theorem arc_of_cell (s : Network.Flow.Spectrum Q Δ)
    (s₀ : Data (normalizedLaw Q) (normalizedKernel Q) Δ) (ha : Spherical.Cell.Arc l Q Δ ψ P δ)
    (hH : ∀ᶠ i in l, Reference.Generates (H i) (P i)) (hp : Spherical.PowerBound l H) :
    ∃ (k : I → Kernel 2) (G : I → Reference.Source), Arc l P k δ Q Δ ∧
      ∀ᶠ i in l, Reference.Generates (G i) (P i) ∧ Data (P i) (k i) (δ i) ∧
        Interaction.OrthogonalLaw (P i) := by
  obtain ⟨hd,_,k,G,hk,hb,hc,ht⟩ := ha
  have hm := Motion.of_point s₀ (ht.mono fun _ h => h.2.1) hd hk
  exact ⟨k,G,⟨s,hm,hb,Spherical.fourth hH hp,hc⟩,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
