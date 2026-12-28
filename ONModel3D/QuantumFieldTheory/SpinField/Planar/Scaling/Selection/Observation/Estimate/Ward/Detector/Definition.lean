module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Center

/-! # Arbitrary marked coordinates of the posterior score -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open ProbabilityTheory Construction Construction.Mesh
open Construction.Posterior (Window output sampledScore)
open Construction.Mesh.Chain (Label Jet)
open Construction.Mesh.Chain.Detector (joint lift_noise lift_output lift_left)
open scoped Classical

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {n : ℕ}
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ} {V : I → Chain.Label → Fin 2 → Ω → ℝ}

local notation "Noise" => (I × Fin 2 → ℝ)

/-- All ordinary reports contribute to the posterior score. The external
mark is formed from a separate list of distinct output coordinates. -/
def position (T : Grid.Table I) (J : Jet) (ν : Grid.Law) (e : Fin n ↪ I × Fin 2)
    (c : ℝ) (p : Response.Probe.Sample I) : ℝ :=
  (Chain.Table.ofPosterior T.pos ν T.signal T.velocity (output T.signal p)).positionSum J *
    ((∏ k, output T.signal p (e k)) - c)

def picked (T : Grid.Table I) (J : Jet) (e : Fin n ↪ I × Fin 2) (k : Fin n) :
    Observable := fun ω =>
  Chain.Detector.change T.pos J T.velocity (e k) ω *
    ∏ l ∈ Finset.univ.erase k, T.signal (e l) ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector
end
