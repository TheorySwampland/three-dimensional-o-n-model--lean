module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Compact

/-! The actual real source laws simultaneously realize the displaced mirrors and decorrelation at every prescribed accuracy. Compact radial spectrum is used only at the reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Network.Flow Reference
open Critical.Interaction (Conformal)
open Equator.Rigid (normalizedKernel normalizedLaw)
open scoped Topology

variable {I : Type*} {l : Filter I} {P : I → FieldLaw 2} {k : I → Kernel 2}
    {δ : I → ℝ} {G : I → Source} {p : Seminorm ℝ (SpinTest 2)} {C : ℝ}

/-- Real source inputs at one parameter. The base is always the same
normalized cluster law. -/
structure Physical (Q : FieldLaw 2) (p : Seminorm ℝ (SpinTest 2)) (C : ℝ)
    (G : Source) (P : FieldLaw 2) (k : Kernel 2) (δ : ℝ) : Prop where
  experiment : Experiment (normalizedLaw Q) p C G
  moments : RepresentsCompactMoments P k
  smooth : Smooth k
  primary : Conformal k δ

theorem realized {μ : FieldLaw 2} {F : Source}
    (h : Physical Q p C F μ K Δ) (hQ : Base (normalizedLaw Q))
    (hg : Generates F μ) : Mirrors μ ∧ Data μ K Δ := by
  have hc := covariance hg h.moments h.primary
  have hp := h.experiment.half hQ hg
  exact ⟨mirrors hc hp,of_kernel hg h.moments h.smooth (half_plane hc hp) h.primary⟩

theorem physical [l.IsCountablyGenerated] [l.NeBot] (s : Spectrum Q Δ)
    (hQ : Base (normalizedLaw Q))
    (hg : ∀ᶠ i in l, Generates (G i) (P i))
    (h : ∀ᶠ i in l, Physical Q p C (G i) (P i) (k i) (δ i))
    (hd : Tendsto δ l (𝓝 Δ)) (hp : PointLimit l k (normalizedKernel Q))
    (hb : KernelBound l k) (ha : Heights l k δ Q Δ) :
    (∀ᶠ i in l, Mirrors (P i)) ∧ Decorrelation.Cuts l P := by
  have hu := (hg.and h).mono fun _ hi => realized hi.2 hQ hi.1
  have hi := hu.mono fun _ he => he.2
  have hpow := power_bound ((hg.and h).mono fun _ he => ⟨he.1,he.2.experiment⟩)
  exact ⟨hu.mono fun _ he => he.1,cuts s (hg.and hi)
    (compact_of_kernel hd (hi.mono fun _ he => he.conformal) hb)
    (fourth hg hpow) (arbitrary s hi hd hp ha)⟩

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
