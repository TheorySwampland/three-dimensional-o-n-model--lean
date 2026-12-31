module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Phase.Kick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Standard.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Step.Join

/-! The compact source corrections agree in the interior and converge to the original unnormalized exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase

open Critical Filter MeasureTheory Set
open Planar.Recovery.Plane (space project vacuum)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone planeNet_open planeNet_local)
open Fold (op)
open Tangent (symbol)
open scoped Topology ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {G : Ground H} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {U V : Motion H} {A B : H →L[ℂ] H} {F L : Field 2 → ℂ} {f : Field 2 → ℝ}
    {s t : ℝ}
local notation "𝓜" => planeNet G.net

open Tangent (opposite)
open Radial (Datum signed)
open Stride (Kick)
open Rigid.Special.Axis.Transfer (planeComplex)
open UniqueCFT.Modular (standard)
open Metric

variable {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ T : ℝ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) 1)

theorem exhaust (a : ∀ n, Datum hu ht hm n) (d : Data G j hm c Δ)
    (ha : AngleReach j (standard G.base.1 G.base.2) ht)
    (b : ∀ n i, RayAction (G.net.cut 0) j ((a n).sample i))
    (he : MemLp (fun w => Real.exp ((T • Sphere.half hu : Lp ℝ 2 Q.toMeasure) w)) 2 Q.toMeasure)
    (hc : UniqueCFT.Modular.Cyclic (𝓜 (ball 0 2)) (NormedSpace.normalize (j (expVector he)))) :
    Nonempty (Stride.Exhaust G (j (expVector he)) (fun n => j (compact hr hΔ (a n) T))) := by
  choose k hk using fun n => realize hr hΔ (a := a n) d ha (b n) T
  exact ⟨k,fun R _ => common hr hΔ d a k hk R,
    ⟨2,two_pos,Standard.unnormalize hc⟩,Radial.vector_limit hu j a hr hΔ T he⟩

theorem normalize {x : H} (h : Planes G x) : Planes G (NormedSpace.normalize x) := by
  intro u h' hu hh
  obtain ⟨p⟩ := h u h' hu hh
  refine ⟨p.left,p.right,?_,?_,p.left_out,p.right_out,p.left_in,p.right_in,p.transit⟩
  · rw [NormedSpace.normalize,← Complex.coe_smul,map_smul,p.fix_left]
  rw [NormedSpace.normalize,← Complex.coe_smul,map_smul,p.fix_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase
end
