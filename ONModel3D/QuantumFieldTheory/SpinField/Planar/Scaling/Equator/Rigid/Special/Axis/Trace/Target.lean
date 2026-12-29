module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Net
import UniqueCFT.Analysis.Modular.Algebra

/-! Time translates of bounded equal-time operators suffice for
locality of the one-leg spectrum. Only coordinate rectangles occur. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Filter Set MeasureTheory Margin
open Critical.Rotation (EnergyPoint Plane)
open Equator.Loop.Time.Light (Index mesh)
open Equator.Loop.Time.Light.Plane (Hilbert time time_star time_origin localNet origin rectangle)
open NonGaussian (betaChi)
open NonGaussian.Harmonic.Spectrum (Law)
open UniqueCFT.Modular (localSpace selfAdjoint_mem realOrbit)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ}
    {V : Ultrafilter Index} {t : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν}
    {hv : (V : Filter Index) ≤ mesh U} {ht : Tendsto t U atTop}
    {σ : Measure EnergyPoint} {P : QFTInfra.Foundation.Point 2 → ℝ}
    {Z : ℕ → Plane → Hilbert hν hv ht}

def ContainsTime (G : Ground (Hilbert hν hv ht)) : Prop :=
  ∀ O : Region, IsOpen O → ∀ (s : ℝ) (d e : ℂ),
    (∀ z ∈ rectangle d e, ofSpaceTime s z.im z.re ∈ O) →
    ∀ A ∈ localNet hν hv ht (rectangle d e),
      time hν hv ht s * A * star (time hν hv ht s) ∈ G.net.alg O

variable {G : Ground (Hilbert hν hv ht)}

theorem ContainsTime.real (h : ContainsTime G) (hΩ : G.vacuum = origin hν hv ht)
    {O : Region} (ho : IsOpen O) {s : ℝ} {d e : ℂ}
    (hs : ∀ z ∈ rectangle d e, ofSpaceTime s z.im z.re ∈ O)
    {x : Hilbert hν hv ht}
    (hx : x ∈ localSpace (localNet hν hv ht (rectangle d e)) (origin hν hv ht)) :
    time hν hv ht s x ∈ Vacuum.network G O := by
  let T := time hν hv ht s
  let Ω := origin hν hv ht
  let K := localNet hν hv ht (rectangle d e)
  change x ∈ T ⁻¹' (Vacuum.network G O : Set _)
  change x ∈ closure (realOrbit K Ω : Set _) at hx
  refine closure_minimal ?_
    ((Vacuum.network G O).isClosed.preimage T.continuous) hx
  rintro _ ⟨A,hA,ha,rfl⟩
  have he : IsSelfAdjoint (T * A * star T) := by
    rw [IsSelfAdjoint,star_mul,star_mul,star_star,ha.star_eq,mul_assoc]
  have htΩ : star T Ω = Ω := by
    dsimp only [T,Ω]
    rw [← time_star hν hv ht (by simp : 0 ≤ (s : ℂ).im)]
    exact time_origin hν hv ht (by simp)
  have hmem := selfAdjoint_mem (h O ho s d e hs A hA) he G.vacuum
  change T (A Ω) ∈ localSpace (G.net.alg O) G.vacuum
  change T (A (star T G.vacuum)) ∈ _ at hmem
  have hfix : star T G.vacuum = Ω := by rw [hΩ]; exact htΩ
  rwa [hfix] at hmem

theorem HeatPairs.rectangles (hh : HeatPairs σ Z) (h : Law P σ)
    (hΩ : G.vacuum = origin hν hv ht) (htime : ContainsTime G)
    (hl : ∀ n y (d e : ℂ),
      (∀ x ∈ tsupport (bump n y), (⟨x 1,x 0⟩ : ℂ) ∈ rectangle d e) →
      Z n y ∈ localSpace (localNet hν hv ht (rectangle d e)) (origin hν hv ht)) :
    ∃ J : Lp ℂ 2 σ →ₗᵢ[ℂ] Hilbert hν hv ht, Crossing.InNet G J := by
  have := h.locallyFinite
  let X (n : ℕ) := (hh.mem h n).toLp _
  have hX (n : ℕ) : ⇑(X n) =ᵐ[σ] spatialFactor n := (hh.mem h n).coeFn_toLp
  have hg := hh.gram h hX
  have hd := total (h.cone.mono fun _ hz => hz 0) hX
  refine ⟨hg.isometry hd,?_⟩
  intro O ho f u hf hc hu hs
  refine local_of_translates (hg.isometry hd) (hf.continuous.integrable_of_hasCompactSupport hc)
    hu hX ?_
  filter_upwards [Trace.rectangles ho hc hs] with n hn p hp
  obtain ⟨d,e,hb,hr⟩ := hn p hp
  rw [show hg.isometry hd (shift p (X n)) = _ from hg.isometry_apply hd (n,p)]
  exact htime.real hΩ ho hr (hl n p.2 d e hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
end
