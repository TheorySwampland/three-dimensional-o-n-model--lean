module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Dose

/-! # A dose bound for the reported central block

The offset and all the geometry are fixed in this estimate. The
information is a property of the true retained signals. It is charged
only once per selected group of height windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

variable {I : Type} [Fintype I] (N : Nets) (W : Grid.Window) (ν : Grid.Law)
    (r : ℕ) (ω : Nets.Sample) (b : Bool) (j : I → Nets.Label) (A : Finset I)
    (c : Site) (L : ℕ) (v : Site) (w : Point 2) (J : Finset Site)

def keptInfo (x : Profile) : ℝ≥0∞ :=
  information c L (kept N W ν r ω b j A x) (kept_measurable N W ν r ω b j A x) v J

def keptDose (V : List (Finset Site)) (C : ℝ≥0∞) : Prop :=
  DoseBound C (V.map (selected N.k N.D w)) (fun a =>
    keptInfo N W ν r ω b j A c L v J
      (fun i => Height.Minimum.observe a (Height.point N.k N.D i-w)))

def incidentGroups (V : List (Finset Site)) : Prop :=
  ∀ U ∈ V, U.Nonempty ∧ ∀ x ∈ U, touches N r ω c L v (b,x)

variable {N W ν r ω b j A c L v w J}

theorem Panel.smallAt_le (p : Panel N r ω b j A c L v) (hD : 0 < N.D)
    {V : List (Finset Site)} (hV : incidentGroups N r ω b c L v V) {R : ℕ}
    (hR : 84 * (width L : ℝ) ≤ N.length b * N.D * (R : ℝ))
    {C : ℝ≥0∞} (hb : keptDose N W ν r ω b j A c L v w J V C)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hc : price R ^ V.length * (2 * C) ≤ ENNReal.ofReal (ξ^2)) :
    smallAt N W ν r ω b j A c L v w J ≤ ξ := by
  apply Height.Distance.mean_le hξ
  refine (level_gap c L v J (S := kept N W ν r ω b j A)
    (measurable_kept N W ν r ω b j A) N.k N.D w (V := V) (R := R)
    (fun U hu => (hV U hu).1) ?_ hb).trans hc
  exact fun U hu => p.height_radius hD hR (hV U hu).1 (hV U hu).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
