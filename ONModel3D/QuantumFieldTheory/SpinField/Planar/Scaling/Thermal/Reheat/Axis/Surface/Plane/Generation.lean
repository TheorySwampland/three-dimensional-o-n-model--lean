module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Net
public import UniqueCFT.Conformal.Spectrum.Horizontal
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Compact generation implies additivity for every realized plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter Set Metric
open Equator.Loop.Time Equator.Loop.Time.Light
open Light.Plane (Framed At InRect)
open Ultra Recover
open UniqueCFT.Entropy UniqueCFT.Entropy.Planar

variable {V : Ultrafilter Index} {t : ℕ → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer}
    {P : Light.Patch} {D : Set ℂ} {X : operators Wave.Layer}

open UniqueCFT.GNS.Spectrum.Completion (Generated)

/-- Joint compact readings can be generated using arbitrarily small windows inside the region. -/
def Generation (t : ℕ → ℝ) (J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) : Prop :=
  ∀ (D : Set ℂ) (T : VonNeumannAlgebra H), IsOpen D →
    (∀ K : Set ℂ, IsCompact K → K ⊆ D →
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, rectNet t J (ball z δ) ≤ T) →
    broadNet t J D ≤ T

theorem Generation.cover (h : Generation t J)
    {T : VonNeumannAlgebra H} (hd : IsOpen D)
    (hu : ∀ z ∈ D, ∃ E : Set ℂ, IsOpen E ∧ z ∈ E ∧ rectNet t J E ≤ T) :
    broadNet t J D ≤ T := by
  apply h D T hd
  intro K hK hk
  let c := {E : Set ℂ | IsOpen E ∧ rectNet t J E ≤ T}
  have hc : K ⊆ ⋃₀ c := by
    intro z hz
    obtain ⟨E,he,hz',hE⟩ := hu z (hk hz)
    exact Set.mem_sUnion.mpr ⟨E,⟨he,hE⟩,hz'⟩
  obtain ⟨δ,hδ,hδ'⟩ := lebesgue_number_lemma_of_metric_sUnion (c := c) hK (fun _ he => he.1) hc
  refine ⟨δ,hδ,fun z hz => ?_⟩
  obtain ⟨E,he,hE⟩ := hδ' z hz
  exact (rectNet_mono t J hE).trans he.2

theorem Generation.generated (h : Generation t J) :
    Generated (rectNet t J) :=
  ⟨rectNet_mono t J,fun D _ hd hu =>
    (rectNet_le_broadNet t J D).trans (h.cover hd hu)⟩

theorem Generation.eq (h : Generation t J) (hd : IsOpen D) :
    broadNet t J D = rectNet t J D :=
  le_antisymm (h.cover hd fun _ hz => ⟨D,hd,hz,le_rfl⟩)
    (rectNet_le_broadNet t J D)

theorem Generation.mem (h : Generation t J) (hd : IsOpen D)
    {P : Light.Patch} {X : Light.Ultra.operators Light.Wave.Layer}
    (hP : At V t D P) (hX : Light.Wave.On V P X) :
    pullback J (operator V X) ∈ rectNet t J D := by
  rw [← h.eq hd]
  exact mem_broadNet J hP hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
