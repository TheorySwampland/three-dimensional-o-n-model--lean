module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Representation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial

/-! Returning to the realizing mesh in the real-component unit.
Regularity of the magnetic table, internal symmetry and the Wick
bound hold without stationarity. The two-point formula at a fixed
law then removes all contacts in the higher compact moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter NonGaussian NonGaussian.Pairing
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {a : ℕ → Spacing} {Δ η : ℝ}

def normalizer (Q : FieldLaw 2) (hu : 0 < line Q 1) : Spacing :=
  ⟨(Real.sqrt (line Q 1))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hu)⟩

theorem normalized_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hu : 0 < line Q 1) :
    HasFieldLimit atTop
      (fun i => law ν S (adjust (normalizer Q hu) (probeUnit ν S p)) (a i)) (normalizedLaw Q) :=
  FirstZero.Orbit.change_limit hS (Selection.probe_limit_of_tendsto hν hS hp ha hl)
    (normalizer Q hu)

theorem normalized_regular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hu : 0 < line Q 1) :
    FirstZero.RegularLaw (normalizedLaw Q) ∧ OrthogonalLaw (normalizedLaw Q) ∧
      WordBound (normalizedLaw Q) := by
  obtain ⟨a, ha, hl⟩ := hQ
  have h := normalized_limit hν hS hp ha hl hu
  exact ⟨FirstZero.RegularLaw.of_limit (fun j => FirstZero.law_regular hν hS _ (a j)) h,
    orthogonal_of_tendsto h.1 (fun j => orthogonal_law hν hS _ (a j)),
    WordBound.of_tendsto h (Eventually.of_forall fun j => Compact.law_wordBound hν hS _ (a j))⟩

theorem normalized_scales (hs : Scales Q Δ) (hu : 0 < line Q 1) :
    Scales (normalizedLaw Q) Δ :=
  Collision.scales_adjust hs (normalizer Q hu)

theorem normalized_analytic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    FirstZero.Ball.Analytic (normalizedKernel Q) := by
  obtain ⟨_, _, _, _, ha⟩ := Magnetic.reconstructs hν hS hp hQ
  exact fun n l x hx => analyticAt_const.mul (ha n l x hx)

theorem Growth.normalized_moments (hg : Growth ν η)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ) :
    RepresentsCompactMoments (normalizedLaw Q) (normalizedKernel Q) := by
  obtain ⟨_, _, hu, hc⟩ := hg.calibrated hν hS hp hQ hs
  obtain ⟨_, _, hr, hk⟩ := normalized_reconstruction hν hS hp hQ hu
  exact Compact.represents_of_wordBound (normalized_regular hν hS hp hQ hu).2.2 hr.1 hk hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
