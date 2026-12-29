module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Reduction.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Power

/-! A physical axis measurement forces the future phase against the
entire past subspace of the same net, at the endpoint of the unit diamond. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open MeasureTheory Critical Collision Margin Vacuum UniqueCFT.Cap
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector
open QFTInfra.Foundation QFTInfra.WightmanAxiom Set
open Projection.Inversion (TwoPoint ordered)
open Transfer (past)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {σ : Measure EnergyPoint}
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {q B C Δ : ℝ}
    {τ : Measure ℝ} {P : Point 2 → ℝ}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {A : JointField 2 Y (Fin 2)}

theorem future (K : Kinematics G) (hD : Sector.DiskLaw G)
    (hP : UniqueCFT.Entropy.Pulse.Propagates G.net)
    (hY : UniqueCFT.Entropy.Sector.Rays G)
    (hV : ∀ θ, R θ G.vacuum = G.vacuum)
    (hR : ∀ θ (V : Region), IsOpen V →
      conjugate (R θ) (G.net.alg V) = G.net.alg (rotate θ '' V))
    (hJ : Crossing.InNet G J)
    (ht : T.Covariant G.net.alg) (hΩ : ∀ s, T.op (ofSpaceTime s 0 0) G.vacuum = G.vacuum)
    (hmove : ∀ s x, J (timePhase s x) = T.op (ofSpaceTime s 0 0) (J x))
    (h : Law P σ) (hr : Radial P) (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal B • Spectral.weight q)
    (hp : TwoPoint A Δ C) (hΔ : 0 ≤ Δ)
    (hleg : ∀ f g : RealTest, HasCompactSupport ⇑f → HasCompactSupport ⇑g →
      Integrable (ordered Δ C f g) ∧
      ⟪spectralLeg σ f, spectralLeg σ g⟫_ℂ = ∫ u, ordered Δ C f g u)
    (hd : ∀ D : Set (Point 2), D.Nonempty → IsOpen D →
      Dense (Submodule.span ℂ (Projection.windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ)))
    (hclose : ∀ D : Set (Point 2),
      closure (Projection.windows (spectralLeg σ) D) = (realWindows σ D : Set (Lp ℂ 2 σ)))
    {F : RealTest} (hf : Projection.Inside Projection.Inversion.future F) :
    Projection.phaseFactor Δ • J (spectralLeg σ F) ∈
      (network G (wedgeCoordinates '' past 1)).symplComp := by
  have := h.locallyFinite
  have hw : ∀ V : Region, IsOpen V →
      conjugate (R Real.pi) (G.net.alg V) = G.net.alg (halfTurn '' V) := by
    simpa only [Turn.rotate_pi] using hR Real.pi
  let H := changeOrigin K (hV Real.pi) hw
  have hz := defect K H hJ ht hΩ hmove (hJ.transports h hr hm hq hcap H hV hR)
    (fun t _ => Turn.standard H hV hR t) (Vacuum.chart K hD hP hY (hV Real.pi) hw)
    h hm hq hcap hp hΔ hleg hd hclose
  let L := fun b => network G (wedgeCoordinates '' past b)
  have hmono : Monotone L := by
    intro a b hab
    apply Vacuum.mono G
    apply Set.image_mono
    exact fun x hx => hx.trans_le (sub_le_sub hab le_rfl)
  exact Transfer.future_at_one_of_windows hleg hd hclose
    (fun b _ => maps hJ (Transfer.past_open b)) hz hmono hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
