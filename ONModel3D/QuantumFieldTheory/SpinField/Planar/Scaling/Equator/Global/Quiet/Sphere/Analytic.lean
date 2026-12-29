module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Curvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Curvature and the fixed-law source pressure use a single magnetic
field unit. Evaluate the primitive with a finite cutoff directly in this
law, and identify its derivative by a genuine tilted expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Critical.Interaction MeasureTheory Set Filter Real ProbabilityTheory
open NonGaussian (betaChi)
open Peak.Curvature (density HasPart)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {μ : FieldLaw 2} {p : RealTest} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hs : Scales μ Δ)

theorem freeEnergy_analytic (T : ℝ) : AnalyticAt ℝ (freeEnergy hν hS hp hμ hs) T := by
  have h := calibrate hν hS hp hμ hs
  obtain ⟨_,_,hl⟩ := hμ
  have hi : integrableExpSet (whole h.2.1) μ.toMeasure = univ :=
    eq_univ_of_forall (whole_laplace h.2.1 h.2.2 h.1 (Recovery.Plane.mirror_preserving hν hS hl))
  exact analyticAt_cgf (X := whole h.2.1) (μ := μ.toMeasure) (by rw [hi,interior_univ]; trivial)

theorem smooth_freeEnergy : ContDiff ℝ 1 (freeEnergy hν hS hp hμ hs) :=
  contDiff_iff_contDiffAt.mpr fun T => (freeEnergy_analytic hν hS hp hμ hs T).contDiffAt

theorem integral_energy {s : ℝ} (h : 0 < s) :
    let F := freeEnergy hν hS hp hμ hs
    let d := 3-Δ
    IntegrableOn (density (profile F d)) (Ioi s) ∧
      π^2 * (∫ u in Ioi s, density (profile F d) u) = F (s^(-(d/2))) :=
  integrate (smooth_freeEnergy hν hS hp hμ hs) (freeEnergy_zero hν hS hp hμ hs)
    (by linarith only [(calibrate hν hS hp hμ hs).1.2]) h

private theorem profile_at {F : ℝ → ℝ} {d T : ℝ} (hd : 0 < d) (hT : 0 < T) :
    T^(3*(1/d)-1) * (2*π^2/d * profile F d (T^(-2*(1/d)))) = deriv F T := by
  rw [profile,← rpow_mul hT.le,← rpow_mul hT.le,
    show -2*(1/d)*(-(d/2)) = 1 by field_simp, rpow_one]
  rw [show T^(3*(1/d)-1) = T^(3*(1/d)) / T from rpow_sub_one hT.ne' _]
  rw [show -2*(1/d)*(3/2) = -(3*(1/d)) by ring,rpow_neg hT.le]
  have hp := rpow_pos_of_pos hT (3*(1/d))
  field_simp

theorem freeEnergy_profile {T : ℝ} (hT : 0 < T) :
    let F := freeEnergy hν hS hp hμ hs
    let d := 3-Δ
    HasDerivAt F (T^(3*(1/d)-1) *
      (2*π^2/d * profile F d (T^(-2*(1/d))))) T := by
  have hd : 0 < 3-Δ := by linarith only [(calibrate hν hS hp hμ hs).1.2]
  dsimp only
  rw [profile_at hd hT]
  exact (freeEnergy_analytic hν hS hp hμ hs T).differentiableAt.hasDerivAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
