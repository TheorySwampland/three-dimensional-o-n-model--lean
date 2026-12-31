module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Invariant

/-! Apply the remote trace estimate to a scalar. Spatial cubic
symmetry is only part of the scalar interface and does not
enter the prediction argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Frame (traceWord)
open Threshold (axial axial_pos)
open Gap.Infinity (reduced)
open WallFilter (Scalar Reading)

variable {F : Frame} {w r : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {b : ℝ}

theorem centered_pair (hν : IsFreeBoundaryState betaChi F.ν)
    (h : Scalar F.A) (ha : Reading F.ν b F.A) (w : ℕ) (z : Site) :
    F.traceTerm (site w) z =
      Gap.pairing F.ν (reduced F.ν (traceWord (site w))) (shift z F.A) /
        (axial F.ν w / 2) := by
  exact centered_pair_invariant hν h.invariant ha w z

def Remote (ν : ProbabilityMeasure (SpinConfiguration 2)) (k N : ℕ) (q C : ℝ) :=
  ∀ ⦃F : Frame⦄, F.ν = ν → ∀ ⦃w r : ℕ⦄, N ≤ w → k*w ≤ r →
    ∀ ⦃b : ℝ⦄, ⌊b⌋₊ ≤ r → Scalar F.A → Reading F.ν b F.A →
    ∀ z : Site, 10 * ((r:ℝ)+r) < ‖z‖ →
      |F.traceTerm (site w) z| ≤ C * ((w:ℝ)/r)^q * prediction F.A r

theorem remote (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (k N : ℕ) (q C : ℝ), 0 < k ∧ 64 ≤ N ∧ 1 < q ∧ 0 < C ∧ Remote ν k N q C := by
  obtain ⟨k,N,q,C,hk,hN,hq,hC,h⟩ := remote_invariant hν
  refine ⟨k,N,q,C,hk,hN,hq,hC,?_⟩
  intro F hF w r hw hr b hb hs
  exact h hF hw hr hb hs.invariant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
