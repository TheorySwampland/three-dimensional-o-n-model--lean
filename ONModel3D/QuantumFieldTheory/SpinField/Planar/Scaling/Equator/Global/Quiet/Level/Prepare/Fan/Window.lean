module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Approximate
import Mathlib.Tactic.Linarith

/-! Approximate masked upper densities by physical angular
sums, with one scale for every density under the same weight bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan

open Critical Filter MeasureTheory Set Real NonGaussian Stack
open QFTInfra.Foundation (Point)
open Critical.Rotation (Plane)
open Recovery.Plane (space future)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ A s : ℝ}
    {F : Point 2 → ℝ} {V : Lp ℝ 2 Q.toMeasure}

/-- Physical action of trace readings from the open half plane. -/
def Acts (M : VonNeumannAlgebra H) (j : space Q →ₗᵢ[ℂ] H)
    (hm : RepresentsMoments Q m) (c : ℝ) : Prop :=
  ∀ {ψ : Plane → ℝ} {X : Lp ℝ 2 Q.toMeasure}, RayReading hm c ψ X →
    (∀ q ∈ tsupport ψ, 0 < q 1) → RayAction M j X

theorem masked (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hact : Acts M j hm c) (h : Upper (3-Δ) A F) (hA : 0 < A) (hs : 0 < s) (hs' : s ≤ 1)
    (hV : DensityReads hu (future.indicator fun x => F x * mask s x) V) :
    Approximates M j (tilt_preserving hν hS hp hQ) s (A * prepareScale Δ) V := by
  intro ε hε
  have hc := hV.limit ⟨hΔ.1,by linarith only [hΔ.2]⟩ (h.masked s).exhaust
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hc _ (half_pos hε)).exists
  have hw := (h.masked s).window n
  obtain ⟨Y,hY⟩ := hw.rays hν hS hp hQ hm c
  have hb := (h.masked s).exhaust.le n
  have hq := hw.quad_ray hu hν hS hp hQ hΔ hA hb hY
  obtain ⟨N,hN,hN'⟩ := ((eventually_gt_atTop 0).and
    (Metric.tendsto_nhds.mp hq _ (half_pos hε))).exists
  refine ⟨N,fun i => Y (node N i),hN,fun i => ?_,fun i => ?_,?_⟩
  · exact hact (hY _) (hw.flatTest_inside _ (node_mem hN i.isLt.le))
  · refine RayReading.tame hu hr hΔ (hY _) hA.le (leaf_nonneg hw.window.2 _ _)
      (leaf_le hw.window.2 hb _ _) (mul_pos hA (prepareScale_pos _)) ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (size_lt_prepareScale Δ).le (sq_nonneg A)
  · rw [← quad_eq_total _ hN (h.zero_ray hu hs hs' hY),norm_sub_rev,← dist_eq_norm]
    exact ((dist_triangle _ _ _).trans (add_le_add hN'.le hn.le)).trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan
