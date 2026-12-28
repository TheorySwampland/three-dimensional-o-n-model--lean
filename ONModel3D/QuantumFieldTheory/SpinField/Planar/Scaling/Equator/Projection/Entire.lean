module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Fixed

/-!
# An all-scalar criterion for one calibrated cluster law

The quantitative hypothesis is a subfactorial bound on the norms of
words made from each finite table of test functions. The algebra,
its spacelike commutant and the joint one-leg realization are built
inside the proof. The projection test uses the given Wightman
moments with no choice of Hilbert space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open MeasureTheory NonGaussian Inversion Orbit
open Rigid (Calibrated line cluster_orthogonal)
open ConformalFieldTheory.Ward (RealTime)
open scoped Topology

def outside : Set (Point 2) := {x | 1 + |x 0| < ‖plane x‖}

theorem outside_open : IsOpen outside :=
  isOpen_lt (continuous_const.add (continuous_apply 0).abs) Shift.plane_continuous.norm

theorem outside_nhds : outside ∈ 𝓝 (![0, 2, 0] : Point 2) := by
  apply outside_open.mem_nhds
  change 1 + |(![0,2,0] : Point 2) 0| < ‖plane ![0,2,0]‖
  rw [EuclideanSpace.norm_eq]
  norm_num [plane, Fin.sum_univ_two, Real.norm_eq_abs]

variable {μ : FieldLaw 2} {B : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {Δ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {D₀ : Set (Point 2)} {a : Point 2} {P : Set RealTest}
    (h : Comparison W Δ (line μ 1) region D₀)
    (hm : Reconstructs μ B W) (hu : Calibrated μ Δ) (ha : 0 < line μ 1)
    (hΔ : 0 ≤ Δ) (hd : Δ < 1) (h₀ : D₀ ∈ 𝓝 a) (hsub : D₀ ⊆ region)
    (hi : Entire.Tests P region) (he : Entire.Tests P outside) (hg : Entire.Growth W P)

include h hm hu ha hΔ hd h₀ hsub hi he hg

theorem Comparison.realTime (ho : OrthogonalLaw μ) (n : ℕ) (l : Fin n → Fin 2) :
    RealTime Δ (W n l) := by
  obtain ⟨E, _, _, _, J, hr, had, hl, hw⟩ := hm.2.2.2.1.vacuum
  let A : Entire.System J P :=
    ⟨hr, had, hi.total Shift.region_nhds hr had hw hm.2.2.2.1, hg.series hr had hw⟩
  have hp := A.pulses hi
  have hp' := A.external hl (D := region) (fun {_} hx => spacelike_of_far hx) he
  have ht := hu.twoPoint ha hm hw hr (had 0) hΔ hd
  exact realTime_of_patch hm ho hr had hw hp hp' outside_nhds ht hΔ h₀ hsub
    (dense_of_expansion (A.algebra_eq region).subset A.expands)
    ((comparison_iff hr had hw ht).mp h) l

theorem Comparison.fixed_of_growth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    (∀ n l, RealTime Δ (W n l)) ∧ Scales μ Δ ∧ Law.dimension p μ = Δ ∧
      (∀ t, timeAct p t μ = μ) ∧ Conformal (Magnetic.kernel μ) Δ := by
  have hs := h.realTime hm hu ha hΔ hd h₀ hsub hi he hg (cluster_orthogonal hν hS hμ)
  exact ⟨hs, fixed_of_realTime hν hS hp hμ hm hu ha hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
