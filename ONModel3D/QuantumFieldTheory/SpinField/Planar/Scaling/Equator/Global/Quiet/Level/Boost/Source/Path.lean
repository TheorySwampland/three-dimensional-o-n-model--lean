module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The angular path of a compact source, with a common Gaussian
moment bound for every leaf and every divided difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Critical Filter MeasureTheory Set Real NonGaussian
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open scoped Topology ContDiff

open Recovery.Plane (space)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {c Δ A B σ : ℝ} {F : Point 2 → ℝ} {Y : ℝ → Lp ℝ 2 Q.toMeasure}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}

def Carries (hm : RepresentsMoments Q M) (c : ℝ) (N : VonNeumannAlgebra H)
    (j : space Q →ₗᵢ[ℂ] H) : Prop :=
  ∀ {f : Plane → ℝ} {Z : Lp ℝ 2 Q.toMeasure}, RayReading hm c f Z →
    (∀ p ∈ tsupport f, 0 < p 1) → RayAction N j Z

def Good (N : VonNeumannAlgebra H) (j : space Q →ₗᵢ[ℂ] H)
    (σ : ℝ) (Z : Lp ℝ 2 Q.toMeasure) : Prop :=
  RayAction N j Z ∧ Tame Q.toMeasure rate σ Z

include hν hS hp hQ hu hΔ

set_option maxHeartbeats 900000 in
theorem Interior.path (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hc : Carries hm c N j) (h : Interior F)
    {x : Lp ℝ 2 Q.toMeasure} (hx : DensityReads hu (future.indicator F) x) :
    ∃ σ > (0:ℝ), ∃ Y : ℝ → Lp ℝ 2 Q.toMeasure, Continuous Y ∧
      (∀ θ, Good N j σ (Y θ)) ∧
      (∀ θ φ : ℝ, Good N j σ ((θ-φ)⁻¹ • (Y θ - Y φ))) ∧
      x = ∫ θ in 0..π, Lp.compMeasurePreserving _ (tilt_preserving hν hS hp hQ θ) (Y θ) := by
  obtain ⟨A,hA,ha⟩ := upper (d := 3-Δ) h.smooth h.compact h.nonneg
  obtain ⟨Y,hY⟩ := h.rays hν hS hp hQ hm c
  obtain ⟨B,hB,f,hs,hf,h₀,hb,hg⟩ := h.quotient_bound (3-Δ)
  obtain ⟨Z,hZ⟩ := exists_ray hν hS hp hQ hm c hs hf
  let L := √((2*B)^2*size Δ + A^2*size Δ + 1)
  have hn := size_nonneg Δ
  have hL : 0 < L := by unfold L; positivity
  have he : L^2 = (2*B)^2*size Δ + A^2*size Δ + 1 := sq_sqrt (by positivity)
  refine ⟨2*L,by positivity,Y,Interior.continuous hu hΔ h ha hY,?_,?_,
    (Interior.integral hν hS hp hQ hu hΔ h ha hY hA hx).symm⟩
  · intro θ
    refine ⟨hc (hY θ) (h.inside θ),?_⟩
    have ht := RayReading.tame hu hr hΔ (hY θ) hA.le (leaf_nonneg h.nonneg 1 θ)
      (leaf_le h.nonneg ha.le 1 θ) hL (by rw [he]; linarith [show 0 ≤ (2*B)^2*size Δ by positivity])
    exact ht.mono rate_pos hL (by linarith)
  intro θ φ
  have hq := quotient_reading hν hS hp hQ hu hY θ φ
  refine ⟨hc hq (h.quotient_inside θ φ),signed hν hS hp hQ hu hΔ hr hq hZ hB.le
    (hg θ φ) hb hL ?_⟩
  rw [he]
  linarith [show 0 ≤ A^2*size Δ by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
