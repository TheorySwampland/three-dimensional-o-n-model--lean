module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Power

/-! The ordinary-wedge measurements bound the full angular family
for one fixed smooth source, with arbitrary past and future tips. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open MeasureTheory Filter Critical Collision Margin Vacuum
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial)
open UniqueCFT.Modular.Inclusion (Ground Kinematics StandardAt)
open UniqueCFT.Geometry.Wedge (ofSpaceTime Translation Motion conjugate)
open UniqueCFT.Geometry.Sector (cone wedge)
open UniqueCFT.Geometry.Cone (vertical)
open Transfer (diamond physicalDiamond)
open Projection (Inside)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {σ : Measure EnergyPoint}
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {a b q C : ℝ} {n : ℕ}
    {τ : Measure ℝ} {P : QFTInfra.Foundation.Point 2 → ℝ}

theorem supports (K : Kinematics G) (H : Shift G) (hJ : Crossing.InNet G J)
    (ht : T.Covariant G.net.alg) (hΩ : ∀ s, T.op (ofSpaceTime s 0 0) G.vacuum = G.vacuum)
    (hmove : ∀ s x, J (timePhase s x) = T.op (ofSpaceTime s 0 0) (J x))
    (hB : Boost.Transports G J)
    (hs : ∀ t > (0:ℝ), ∀ θ, StandardAt (G.net.alg (wedge t 0 θ)) G.vacuum)
    (h : Law P σ) (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (ha : 1 ≤ a) (hf : Inside (diamond a 1) (test n)) :
    let z := T.op (ofSpaceTime a 0 0) (J (spectralLeg σ (test n)))
    Constants (network G) z ∧ Supports (network G) z (a+1) (energy σ n) := by
  have := h.locallyFinite
  have hpos : 0 < a+1 := add_pos (one_pos.trans_le ha) one_pos
  have hx := maps hJ (Transfer.diamond_open a 1) _
    (windows_subset_realWindows σ _ ⟨test n,hf,rfl⟩)
  have hy := (Transfer.physicalDiamond_mem ht hΩ hpos _).mp hx
  obtain ⟨g,hg,hc,he,hE⟩ := translated J hm hq hcap n a
  rw [hmove] at he
  rw [he] at hy
  dsimp only
  rw [he,← hE]
  exact Boost.window K H hB hs h.cone hm hq hcap hg hc n hpos hy

theorem caps (ht : T.Covariant G.net.alg) (hΩ : ∀ s, T.op (ofSpaceTime s 0 0) G.vacuum = G.vacuum)
    (hc : Chart (network G)) {x : E} {e : ℝ}
    (hz : Constants (network G) (T.op (ofSpaceTime a 0 0) x))
    (hs : Supports (network G) (T.op (ofSpaceTime a 0 0) x) (a+1) e) :
    Smearing (verticalForm (network G) (T.op (ofSpaceTime a 0 0) x)) (a+1) e ∧
    ∀ b : ℝ, 1 < b → Endpoint (physicalDiamond G a b) x ∧
      form (physicalDiamond G a b) x =
        verticalForm (network G) (T.op (ofSpaceTime a 0 0) x) (a+b) := by
  refine ⟨(hc.disk hz hs).smearing,fun b hb => ?_⟩
  have hle : a + 1 ≤ a + b := add_le_add_right hb.le _
  have hp := hs.positive.trans_le hle
  have hv := hc.vertical_endpoint hs hle
  exact ⟨⟨Transfer.physicalDiamond_standard ht hΩ hp hv.standard,
    (Transfer.physicalDiamond_finiteForm ht hΩ hp x).mpr hv.finite⟩,
    Transfer.physicalDiamond_form ht hΩ hp x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
