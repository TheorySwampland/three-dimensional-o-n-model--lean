module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Real
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Local cyclicity comes from a common Wightman vacuum of the cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Collision MeasureTheory NonGaussian QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

theorem realWindows_closure {σ : Measure EnergyPoint} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {J : JointField 2 H (Fin 2)}
    {V : Lp ℂ 2 σ →ₗᵢ[ℂ] H} (hV : Reading.Realizes J V)
    (hm : ∀ f : RealTest, HasCompactSupport ⇑f → MemLp (Reading.read (windowOf f)) 2 σ)
    (D : Set (Point 2)) :
    closure (Projection.windows (spectralLeg σ) D) = (realWindows σ D : Set (Lp ℂ 2 σ)) := by
  let B : RealTest →ₗ[ℝ] Lp ℂ 2 σ :=
    (V.toContinuousLinearMap.adjoint.restrictScalars ℝ).toLinearMap.comp (Projection.legLinear J)
  have hb (f : RealTest) (hf : HasCompactSupport ⇑f) : B f = spectralLeg σ f := by
    change V.toContinuousLinearMap.adjoint (Projection.leg J 0 f) = spectralLeg σ f
    rw [← spectralLeg_leg hV hm f hf]
    exact DFunLike.congr_fun V.adjoint_comp_self (spectralLeg σ f)
  have he : Projection.windows (spectralLeg σ) D =
      ((Projection.localTests D).map B : Set (Lp ℂ 2 σ)) := by
    ext x
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact ⟨f,hf,hb f hf.1⟩
    · rintro ⟨f,hf,rfl⟩
      have hi : Projection.Inside D f := hf
      exact ⟨f,hi,(hb f hi.1).symm⟩
  change closure (Projection.windows (spectralLeg σ) D) =
    closure (Submodule.span ℝ (Projection.windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ))
  rw [he, Submodule.span_eq]

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {σ : Measure EnergyPoint} {q : ℝ}

theorem realWindows_cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (h : Law (spatial Q) σ)
    (hq : 0 < q) (hy : 0 < line Q 1)
    (hd : ∀ r > (0 : ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    (∀ D : Set (Point 2), D.Nonempty → IsOpen D →
      Dense (Submodule.span ℂ (Projection.windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ))) ∧
    ∀ D : Set (Point 2),
      closure (Projection.windows (spectralLeg σ) D) = (realWindows σ D : Set (Lp ℂ 2 σ)) := by
  obtain ⟨M,W,hM,hk,_⟩ := Magnetic.reconstructs hν hS hp hQ
  have hW := hM.2.2.2.1
  obtain ⟨H,hH,hI,hC,J,hr,had,_,hw⟩ := hW.vacuum
  let := hH
  let := hI
  let := hC
  have := h.locallyFinite
  have hdif (x y : Point 2) (hxy : x ≠ y) := Reading.pair_difference hν hS hp hQ hxy
  have hmarg := energy_marginal hν hS hp hQ h
  have hcap := capped hν hS hp hQ hy hd
  obtain ⟨V,hV⟩ := Reading.realize hM.2.2.1 hk hdif h hw hr (had 0) hmarg hq hcap
  have hm (f : RealTest) (hf : HasCompactSupport ⇑f) :=
    Reading.read_mem hM.2.2.1 hk hdif h (windowOf_smooth f) (windowOf_compact hf)
  refine ⟨fun D hD ho => ?_,realWindows_closure hV hm⟩
  obtain ⟨x,hx⟩ := hD
  exact sector_windows_dense V (spectralLeg σ) (spectralLeg_leg hV hm)
    (spectralLeg_dense hm (h.cone.mono fun _ hz => hz 0) hmarg hq hcap) hr had hw hW (ho.mem_nhds hx)

theorem realWindows_standard (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (h : Law (spatial Q) σ)
    (hq : 0 < q) (hy : 0 < line Q 1)
    (hd : ∀ r > (0 : ℝ), line Q r ≤ line Q 1 * r ^ (-q))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {V : Lp ℂ 2 σ →ₗᵢ[ℂ] E} (hV : Crossing.InNet G V)
    {O : Set UniqueCFT.Geometry.Wedge.Point} (hO : IsOpen O) (hn : O.Nonempty)
    (hnet : Standard (Vacuum.network G O)) : Standard (realWindows σ (wedgeCoordinates ⁻¹' O)) := by
  apply realWindows_standard_of_dense hV hO hnet
  refine (realWindows_cluster hν hS hp hQ h hq hy hd).1 _ ?_ (hO.preimage wedgeCoordinates.continuous)
  obtain ⟨x,hx⟩ := hn
  refine ⟨wedgeCoordinates.symm x, ?_⟩
  simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
