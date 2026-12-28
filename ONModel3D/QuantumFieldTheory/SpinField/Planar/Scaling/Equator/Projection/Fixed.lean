module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Rigidity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Weak

/-!
# The scalar comparison on any source patch

A common localized realization suffices for every component word.
The conclusion includes the motion of the probability law itself,
the exponent recorded by its reference probe, and both the real-time
and the Euclidean identities.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open MeasureTheory NonGaussian Inversion Orbit
open Rigid (Calibrated line cluster_orthogonal)
open ConformalFieldTheory.Ward (RealTime)
open scoped Pointwise Topology

variable {μ : FieldLaw 2} {B : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {Δ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E} {G : Set (E →L[ℂ] E)}
    {D₀ V : Set (Point 2)} {a b : Point 2}

theorem Comparison.fixed (h : Comparison W Δ (line μ 1) region D₀)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hm : Reconstructs μ B W)
    (hu : Calibrated μ Δ) (ha : 0 < line μ 1) (hΔ : 0 ≤ Δ) (hd : Δ < 1)
    (hw : J.Represents W) (hr : J.IsRegular) (had : ∀ i, J.adjoint i = i)
    (h₀ : D₀ ∈ 𝓝 a) (hsub : D₀ ⊆ region) (hv : V ∈ 𝓝 b)
    (hl : ∀ i f, Inside region f → Weak J M i f)
    (hl' : ∀ i f, Inside V f → Weak J M.commutant i f)
    (hg : (M : Set (E →L[ℂ] E)) ⊆ G.centralizer.centralizer)
    (hx : ∀ A ∈ Submonoid.closure (G ∪ star G), Expands J region A) :
    (∀ n l, RealTime Δ (W n l)) ∧ Scales μ Δ ∧ Law.dimension p μ = Δ ∧
      (∀ t, timeAct p t μ = μ) ∧ Conformal (Magnetic.kernel μ) Δ := by
  have ht := hu.twoPoint ha hm hw hr (had 0) hΔ hd
  have hn := (comparison_iff hr had hw ht).mp h
  have hs : ∀ n l, RealTime Δ (W n l) := fun _ l =>
    realTime_of_patch hm (cluster_orthogonal hν hS hμ) hr had hw (Pulses.of_weak hr hl)
      (Pulses.of_weak hr hl') hv ht hΔ h₀ hsub (dense_of_expansion hg hx) hn l
  exact ⟨hs, fixed_of_realTime hν hS hp hμ hm hu ha hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
