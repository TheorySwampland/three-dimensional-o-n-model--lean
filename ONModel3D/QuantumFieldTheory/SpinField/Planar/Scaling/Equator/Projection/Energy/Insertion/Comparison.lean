module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Growth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Bound

/-! The actual calibration and reflected chart provide the growth
estimate for the scalar comparison. At criticality both required
bounds are read from the same cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open MeasureTheory Filter NonGaussian NonGaussian.Pairing Inversion Orbit
open Rigid (Calibrated line)
open Thermal.Crossing.Coulomb (Chart)
open ConformalFieldTheory.Ward (RealTime)
open scoped Topology

variable {μ : FieldLaw 2} {B : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {Δ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {D₀ : Set (Point 2)} {a : Point 2}
    (h : Comparison W Δ (line μ 1) region D₀)
    (hm : Reconstructs μ B W) (hu : Calibrated μ Δ) (ha : 0 < line μ 1)
    (hlo : 1/2 < Δ) (hhi : Δ < 3/4) (h₀ : D₀ ∈ 𝓝 a) (hsub : D₀ ⊆ region)

include h hm hu ha hlo hhi h₀ hsub

theorem Comparison.realTime_of_chart (hw : WordBound μ) (hc : Chart (Magnetic.kernel μ))
    (ho : OrthogonalLaw μ) (n : ℕ) (l : Fin n → Fin 2) :
    RealTime Δ (W n l) :=
  h.realTime_of_gevrey hm hu ha (by linarith only [hlo]) (by linarith only [hhi]) h₀ hsub
    (by norm_num : (1:ℝ) < 5/4) (Entire.Energy.Insertion.growth hm hu ha hw hc hlo hhi) ho n l

theorem Comparison.fixed_of_chart (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    (∀ n l, RealTime Δ (W n l)) ∧ Scales μ Δ ∧ Law.dimension p μ = Δ ∧
      (∀ t, timeAct p t μ = μ) ∧ Conformal (Magnetic.kernel μ) Δ := by
  have hw : WordBound μ := by
    obtain ⟨u,hv,hl⟩ := hμ
    exact WordBound.of_tendsto (Selection.probe_limit_of_tendsto hν hS hp hv hl)
      (.of_forall fun i => Compact.law_wordBound hν hS _ (u i))
  have ht := h.realTime_of_chart hm hu ha hlo hhi h₀ hsub hw
    (Rigid.joint_chart hν hS hp hμ) (Rigid.cluster_orthogonal hν hS hμ)
  exact ⟨ht,fixed_of_realTime hν hS hp hμ hm hu ha ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
