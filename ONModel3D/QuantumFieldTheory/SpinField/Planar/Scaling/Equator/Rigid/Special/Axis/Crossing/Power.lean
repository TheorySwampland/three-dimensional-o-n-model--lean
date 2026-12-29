module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Measure

/-! Exact magnetic power at a supporting law using just one physical
net and its real local realization of the magnetic one-leg spectrum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.InNet

open MeasureTheory Vacuum Margin UniqueCFT.Cap Critical Collision NonGaussian
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ}
    {P : QFTInfra.Foundation.Point 2 → ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {G : Ground E} {R : ℝ → Motion E}
    (K : Kinematics G) (hD : Sector.DiskLaw G)
    (hP : UniqueCFT.Entropy.Pulse.Propagates G.net)
    (hY : UniqueCFT.Entropy.Sector.Rays G)
    (hV : ∀ θ, R θ G.vacuum = G.vacuum)
    (hR : ∀ θ (V : Region), IsOpen V →
      conjugate (R θ) (G.net.alg V) = G.net.alg (rotate θ '' V))

include K hD hP hY hV hR

theorem windows (hl : InNet G J) (h : Law P σ) (hr : Radial P)
    (hm : σ.map Prod.fst = τ) (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) :
    Transfer.Windows τ (fun _ => network G) (fun a => Margin.vector (shiftedEmbedding J a)) := by
  have := h.locallyFinite
  have hw : ∀ V : Region, IsOpen V →
      conjugate (R Real.pi) (G.net.alg V) = G.net.alg (halfTurn '' V) := by
    simpa only [Turn.rotate_pi] using hR Real.pi
  let H := changeOrigin K (hV Real.pi) hw
  exact Boost.windows K H hl.cones (hl.transports h hr hm hq hcap H hV hR)
    (fun t _ => Turn.standard H hV hR t) (Vacuum.chart K hD hP hY (hV Real.pi) hw)
    h.cone hm hq hcap

theorem power {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (h : Law (spatial Q) σ) (hl : InNet G J) (hq : 0 < q) (hy : 0 < line Q 1)
    (hm : ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q) := by
  have hw := windows K hD hP hY hV hR hl h (spatial_radial hν hS hp hQ)
    (energy_marginal hν hS hp hQ h) hq (capped hν hS hp hQ hy hm)
  exact magnetic_power hν hS hp hQ hq hy hm hw.gram hw.local_support hw.approximants

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.InNet
