module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Law

/-! Permit a moving family whose internal action consists only of signed
permutations. The source law and its spectral height stay unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell

open Critical Filter
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedLaw normalizedKernel)
open scoped Topology

def SignedArc {I : Type*} (l : Filter I) (Q : FieldLaw 2) (Δ : ℝ)
    (ψ : RealTest) (P : I → FieldLaw 2) (δ : I → ℝ) : Prop :=
  Tendsto δ l (𝓝 Δ) ∧
  (∀ᶠ i in l, fourth (P i) ψ ≤ fourth (normalizedLaw Q) ψ + 1) ∧
    ∃ (k : I → Kernel 2) (G : I → Reference.Source),
      PointLimit l k (normalizedKernel Q) ∧ CompactBound l k δ ∧ Arbitrary l k δ Q Δ ∧
      ∀ᶠ i in l, Reference.Generates (G i) (P i) ∧ Data (P i) (k i) (δ i) ∧
        SignedLaw (P i)

theorem Arc.signed {I : Type*} {l : Filter I} {Q : FieldLaw 2} {Δ : ℝ}
    {ψ : RealTest} {P : I → FieldLaw 2} {δ : I → ℝ} (h : Arc l Q Δ ψ P δ) :
    SignedArc l Q Δ ψ P δ := by
  obtain ⟨hd,hf,k,G,hk,hb,ha,h⟩ := h
  refine ⟨hd,hf,k,G,hk,hb,ha,h.mono ?_⟩
  exact fun _ hi => ⟨hi.1,hi.2.1,SignedLaw.of_orthogonal hi.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell
end
