module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Smooth.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Smooth.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Transfer

/-! Preserve one compact external polynomial while every smoothed
internal point converges to its magnetic leg. The approximation threshold
is common to all subsequent choices of individual smoothing widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Critical Reference MeasureTheory Network Network.Flow
open Critical.Interaction (Kernel)
open Chain.Scale.Report.Gain.Joining.Spherical (Data)
open Chain.Scale.Report.Gain.Joining.Spherical.Pressure
open Stress.Multiple.Expansion.Window (Block)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Initial.Window (density integrate)
open scoped Classical

variable {μ : FieldLaw 2} {K : Kernel 2} {δ : ℝ} {ψ : RealTest} {Q : FieldLaw 2} {n : ℕ}

theorem smooth_external (s : Data μ K δ) (hK : Hard.Pointwise K) (hψ : Pack.Probe Q ψ)
    (b : Block) (hb : b.compact) (v : Fin n → Mark.Leg)
    (hi : Function.Injective fun i => (v i).1) (hd : ∀ i j, (v i).1 ∉ tsupport ⇑(b.f j)) :
    Integrable (density b (Smooth.external K δ v)) ∧
    ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ m : Fin n → ℕ, (∀ i, N ≤ m i) →
      |(∫ ω, b.value ω * polished ψ δ v m ω ∂μ.toMeasure) -
        integrate b (Smooth.external K δ v)| ≤ ε := by
  have hc (k a) : ContinuousOn (K k a) {y | Function.Injective y} := by
    rw [← Stress.magneticExtension_spin K k a]
    exact (s.conformal.smooth _ _).continuousOn
  obtain ⟨ht,hu⟩ := Smooth.smeared hK hc hb hi hd (fun i => (v i).2.2)
  obtain ⟨h₁,h₂⟩ := Smooth.reading (δ := δ) (Mobius.Table.symmetric s.conformal) v hi hd ht
  refine ⟨h₁,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := Smooth.estimate s hψ hb (fun i => (v i).2.2)
    (fun i => (v i).1) (fun i => (v i).2.1.property) hu ε hε
  refine ⟨N,fun m hm => ?_⟩
  rw [h₂]
  exact hN m hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
