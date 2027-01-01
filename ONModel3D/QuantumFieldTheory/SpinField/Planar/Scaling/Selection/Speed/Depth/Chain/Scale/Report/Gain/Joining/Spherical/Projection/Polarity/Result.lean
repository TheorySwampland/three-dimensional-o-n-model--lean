module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Rod
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Base

/-! The low coordinate of an actual spherical patch intertwines internal reversal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Critical
open Eliminate (Label low averaged)
open Mixed (Graph)
open Mark (negative)
open Letter.Period.Magnetic (N)
open Registration
open Registration.Arm (Anchor)
open Equator.Rigid (normalizedKernel)
open Calibration.High (Supply)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p₀ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    {b : Mark.Book κ} {J : Mark.Space ℝ →ₗ[ℝ] ℝ}
    {c : κ → Label b.lo b.hi →₀ ℝ} {v : κ → Mobius.Table.Outside →₀ ℝ}
    (he : X.F.ends = b.ends) (hc : b.left = averaged s.system s.orthogonal e c)
    (hr : b.right = averaged s.system s.orthogonal e v)
    (h : Mark.Agrees J (normalizedKernel Q) Δ) (hs : Mark.Similar J)
    (hi : Mark.Orbit.Invariant b ℝ) (hg : Mark.Keeps J negative)
    {F : Frame κ} (hF : F.ends = b.ends)
    {L : Mark.Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}
    (hk : Mark.Keeps L negative) (hD : ∀ y, Mark.gram F L (D y) = y)
    {M : Model F} {K H τ : ℝ} {t : Spacing} {n : ℕ}

include he hc hr h hs hi hg hF hk hD in
theorem result {I : Type} {q : I → Atlas.Space} {x : I} {r : ℝ}
    (h₀ : Patch.Ready M K t) (hk₀ : K = 4*M.radius) (z : Anchor (q x))
    (o : Patch.Station M q x H) (a : Arm.Rod M K r n)
    (hh : M.guard*(M.radius*(32*(F.ratio.val^n*r))) ≤ 1/8)
    (hsmall : K*(F.ratio.val^n*r) ≤ 1/4) (price : Arm.Conditions M τ) (δ : ℝ)
    (ho : ∀ g, o.read g = g.value z.pole b L D F) (y : N Graph) :
    Stream.coordinate X.m (Patch.stream h₀ hk₀ z o a hh hsmall price δ (neg y)) =
      Coordinate.spin s p (Stream.coordinate X.m (Patch.stream h₀ hk₀ z o a hh hsmall price δ y)) :=
  base X s e he hc hr h hs hi hg _ _
    (stream_sign s e hF hc hr hk hD h₀ hk₀ z o a hh hsmall price δ ho y)
    (Patch.stream_past h₀ hk₀ z o a hh hsmall price δ y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
