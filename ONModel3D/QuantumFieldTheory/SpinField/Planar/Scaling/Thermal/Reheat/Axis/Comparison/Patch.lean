module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Transfer.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Vanishing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Locality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Trial.Pulses
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read the angular phase on the thermal supporting law, in the same
vacuum as the magnetic pulses. The intrinsic testing sector may be
constructed in any regular reconstruction of the same distributions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom MeasureTheory
open Critical.Rotation (EnergyPoint)
open Equator.Rigid (line spatial Region)
open Equator.Rigid.Special.Axis.Angle (future_of_locality)
open Equator.Rigid.Special.Axis.Crossing (InNet)
open Equator.Rigid.Special.Axis.Vacuum (network)
open Equator.Rigid.Special.Axis.Margin (realWindows_closure sector_windows_dense spectralLeg
  spectralLeg_dense spectralLeg_leg spectralLeg_ordered windowOf windowOf_compact windowOf_smooth
  wedgeCoordinates)
open Equator.Projection (Inside phaseFactor windows leg Pulses)
open Equator.Projection.Inversion (region future)
open NonGaussian.Harmonic.Spectrum (Law)
open UniqueCFT.Modular.Inclusion (Ground)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {S : LatticeFamily} {Q : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {η c C q : ℝ}
    {σ : Measure EnergyPoint}

local notation "pastCone" =>
  wedgeCoordinates '' Equator.Rigid.Special.Axis.Transfer.past 1

theorem Spacetime.phase (L : Spacetime G)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hM : Reconstructs Q M W) (h : Law (spatial Q) σ)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hline : ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q))
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} (hJ : InNet G J)
    {f : RealTest} (hf : Inside future f) :
    phaseFactor (q/2) • J (spectralLeg σ f) ∈ (network G pastCone).symplComp := by
  have hW := hM.2.2.2.1
  obtain ⟨H,hE,hI,hComplete,A,hr,ha,_,hw⟩ := hW.vacuum
  let := hE
  let := hI
  let := hComplete
  have := h.locallyFinite
  have hmarg := energy_marginal hS hg hη hc hC hQ h
  have hcap := spectrum_capped hS hg hη hc hC hQ hy (fun r hr => le_of_eq (hline r hr))
  have hk := (Equator.Projection.intrinsic hM).1
  obtain ⟨V,hV⟩ := Equator.Rigid.Special.Axis.Reading.realize hM.2.2.1 hk
    (pair_difference hS hQ) h hw hr (ha 0) hmarg hq hcap
  have hm (g : RealTest) (hgc : HasCompactSupport ⇑g) :
      MemLp (Equator.Rigid.Special.Axis.Reading.read (windowOf g)) 2 σ :=
    Equator.Rigid.Special.Axis.Reading.read_mem hM.2.2.1 hk (pair_difference hS hQ) h
      (windowOf_smooth g) (windowOf_compact hgc)
  have hdense (D : Set (Point 2)) (hD : D.Nonempty) (ho : IsOpen D) :
      Dense (Submodule.span ℂ (windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ)) := by
    obtain ⟨x,hx⟩ := hD
    exact sector_windows_dense V (spectralLeg σ) (spectralLeg_leg hV hm)
      (spectralLeg_dense hm (h.cone.mono fun _ hz => hz 0) hmarg hq hcap) hr ha hw hW (ho.mem_nhds hx)
  have ht := ordered_pair hS hQ hM hw hr (ha 0) hq h₂ hline
  exact future_of_locality L.kinematics L.disk L.pulse L.rays L.vacuum L.covariance hJ
    h (spatial_radial hS hQ) hmarg hq hcap ht (by linarith only [hq])
    (fun _ _ => spectralLeg_ordered hV hm ht) hdense (realWindows_closure hV hm) hf

theorem Spacetime.comparison (L : Spacetime G)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hM : Reconstructs Q M W) {A : JointField 2 E (Fin 2)}
    (hw : A.Represents W) (hr : A.IsRegular) (ha : A.adjoint 0 = 0)
    (hΩ : G.vacuum = A.vacuum.val)
    (hl : ∀ U : Region, IsOpen U → Pulses A (G.net.alg U) (wedgeCoordinates ⁻¹' U))
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hline : ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q)) :
    Equator.Projection.Comparison W (q/2) (line Q 1) region region := by
  obtain ⟨σ,h⟩ := joint hS hQ
  have hk := (Equator.Projection.intrinsic hM).1
  obtain ⟨V,hV⟩ := Equator.Rigid.Special.Axis.Reading.realize hM.2.2.1 hk
    (pair_difference hS hQ) h hw hr ha (energy_marginal hS hg hη hc hC hQ h) hq
    (spectrum_capped hS hg hη hc hC hQ hy (fun r hr => le_of_eq (hline r hr)))
  have hm (g : RealTest) (hgc : HasCompactSupport ⇑g) :=
    Equator.Rigid.Special.Axis.Reading.read_mem hM.2.2.1 hk (pair_difference hS hQ) h
      (windowOf_smooth g) (windowOf_compact hgc)
  refine comparison_of_exchange hS hg hη hc hC hQ hM h hq h₂ hy hline
    (Equator.Rigid.Special.Axis.Transfer.exchange_of_pulses hΩ hl hr ha hw ?_)
  intro f hf
  rw [← spectralLeg_leg hV hm _ hf.1]
  exact L.phase hS hg hη hc hC hQ hM h hq h₂ hy hline (hV.local hΩ hl) hf

theorem Scalar.MagneticPulses.patch (hp : Scalar.MagneticPulses Q G) (L : Spacetime G)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) : Scalar.Patch Q := by
  obtain ⟨M,W,A,hM,hw,hr,ha,hΩ,hl⟩ := hp
  intro Δ hlo hhi he
  have hy : line Q 1 = 1/2 := by
    have h := component Q one_pos
    rw [he 1 one_pos,Real.one_rpow] at h
    linarith only [h]
  have hline (r : ℝ) (hr : 0 < r) : line Q r = line Q 1 * r ^ (-(2*Δ)) := by
    have h := component Q hr
    rw [he r hr,neg_mul] at h
    rw [hy]
    linarith only [h]
  refine ⟨M,W,0,region,hM,Equator.Projection.Shift.region_nhds,Set.Subset.refl _,?_⟩
  simpa only [mul_div_cancel_left₀ Δ (by norm_num : (2:ℝ) ≠ 0)] using
    L.comparison hS hg hη hc hC hQ hM hw hr ha hΩ hl
      (by linarith only [hlo]) (by linarith only [hhi]) (by linarith only [hy]) hline

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
