module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Cycle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Clip.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Result

/-! A compact translated source is separating for the right
wedge. Insert an annihilating projection, approximate the angle
evolution, and use the terminal exponential error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Critical Filter MeasureTheory Set Real NonGaussian
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open scoped Topology ContDiff

open UniqueCFT.Modular
open Planar.Recovery.Plane (space)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {m : MomentFamily 2} {c Δ : ℝ} {F : Point 2 → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hm : RepresentsMoments Q m) (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {j : space Q →ₗᵢ[ℂ] H} {x : Lp ℝ 2 Q.toMeasure}

include hΔ hr

set_option maxHeartbeats 1200000 in
theorem separation (hc : Carries hm c M j) (hj : j (Planar.Recovery.Plane.vacuum Q) = Ω)
    (ha : AngleReach j (standard h h') (tilt_preserving hν hS hp hQ))
    (hF : Interior F) (hx : DensityReads hu (future.indicator F) x)
    (he : MemLp (fun w => exp (x w)) 2 Q.toMeasure) :
    Cyclic M.commutant (j (expVector he)) := by
  obtain ⟨σ,hσ,Y,hcont,hY,hD,hi⟩ := hF.path hν hS hp hQ hu hΔ hr hc hx
  obtain ⟨b,hb,hn⟩ := Clip.approximation_zero (tilt_preserving hν hS hp hQ) hσ
    (fun θ _ => hY θ) (fun θ _ φ _ _ => hD θ φ) hcont he hi
  refine cycle h' fun A hA hs hz => ?_
  obtain ⟨W,hW⟩ := smooth h h' hA hs
  obtain ⟨ζ,hζ,h₀,hl⟩ := reference hW.orbit hW.self (hW.strong Ω)
  rw [← h₀]
  refine Separate.vanish h' j hj (fun t => (unitary (standard h h') t).toLinearIsometry)
    ζ hζ.continuousAt (norm_nonneg A) hb ?_
  filter_upwards [hn] with L hL
  filter_upwards [hL,eventually_gt_atTop 0] with n hn hn'
  obtain ⟨V,hV,hb,hE,hz'⟩ := hn
  exact fit hj ha hW hl hn' hz hV hb hE hz'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
