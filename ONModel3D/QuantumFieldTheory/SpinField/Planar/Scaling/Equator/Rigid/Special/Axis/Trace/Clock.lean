module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Net
import Mathlib.Tactic.Ring

/-! The one-leg injection obtained from magnetic heat pairs
intertwines the full physical real-time subgroup. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Filter MeasureTheory Critical Collision NonGaussian Margin
open Critical.Rotation (EnergyPoint Plane)
open Equator.Loop.Time.Light (Index mesh)
open Equator.Loop.Time.Light.Plane (Hilbert time time_add localNet origin rectangle)
open NonGaussian.Harmonic.Spectrum (Law)
open UniqueCFT.Modular (localSpace)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (ofSpaceTime Translation)
open UniqueCFT.Entropy.Pulse (planeNet)
open Turn (Event)
open scoped Topology

variable {ν : State} {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    {σ : Measure EnergyPoint}

theorem phase_shift (s : ℝ) (p : Event) (x : Lp ℂ 2 σ) :
    timePhase s (shift p x) = shift (s+p.1,p.2) x := by
  apply Lp.ext
  filter_upwards [timePhase_apply s (shift p x),shift_apply p x,
    shift_apply (s+p.1,p.2) x] with z hz h hz'
  have he : Turn.origin (s+p.1,p.2) z = s*z.1 + Turn.origin p z := by
    simp only [Turn.origin]
    ring
  have hf : timePhaseSymbol s z = Boost.wave (s*z.1) := by
    rw [timePhaseSymbol,Boost.wave,Complex.ofReal_mul,mul_assoc]
  rw [hz,h,hz',he,hf,Boost.wave_add,mul_assoc]

theorem HeatPairs.dynamics {hν : IsFreeBoundaryState betaChi ν}
    {hv : (V : Filter Index) ≤ mesh U} {ht : Tendsto t U atTop}
    {P : QFTInfra.Foundation.Point 2 → ℝ} {Z : ℕ → Plane → Hilbert hν hv ht}
    {G : Ground (Hilbert hν hv ht)} {T : Translation (Hilbert hν hv ht)}
    (hh : HeatPairs σ Z) (h : Law P σ)
    (hΩ : G.vacuum = origin hν hv ht) (hT : T.Covariant G.net.alg)
    (he : ∀ s : ℝ, T.op (ofSpaceTime s 0 0) = time hν hv ht s)
    (hD : ∀ y : ℂ, ∀ r > 0, localNet hν hv ht (Metric.ball y r) ≤ planeNet G.net (Metric.ball y r))
    (hl : ∀ n y (d e : ℂ),
      (∀ x ∈ tsupport (bump n y), (⟨x 1,x 0⟩ : ℂ) ∈ rectangle d e) →
      Z n y ∈ localSpace (localNet hν hv ht (rectangle d e)) (origin hν hv ht)) :
    ∃ J : Lp ℂ 2 σ →ₗᵢ[ℂ] Hilbert hν hv ht, Crossing.InNet G J ∧
      ∀ (s : ℝ) x, J (timePhase s x) = T.op (ofSpaceTime s 0 0) (J x) := by
  have := h.locallyFinite
  let X (n : ℕ) := (hh.mem h n).toLp _
  have hX (n : ℕ) : ⇑(X n) =ᵐ[σ] spatialFactor n := (hh.mem h n).coeFn_toLp
  have hg := hh.gram h hX
  have hd := total (h.cone.mono fun _ hz => hz 0) hX
  let J := hg.isometry hd
  have hj (n : ℕ) (p : Event) : J (shift p (X n)) = time hν hv ht p.1 (Z n p.2) :=
    hg.isometry_apply hd (n,p)
  refine ⟨J,?_,?_⟩
  · intro O ho f u hf hc hu hs
    refine local_of_translates J (hf.continuous.integrable_of_hasCompactSupport hc) hu hX ?_
    filter_upwards [developed ho hc hs] with n hn p hp
    obtain ⟨d,e,y,r,hr,hb,hrect,hsub⟩ := hn p hp
    rw [hj]
    exact Transfer.local_disk hΩ hT he hD hr hrect hsub (hl n p.2 d e hb)
  · intro s x
    rw [he]
    refine hd.induction (P := fun y => J (timePhase s y) = time hν hv ht s (J y))
      (isClosed_eq (J.continuous.comp (timePhase s).continuous)
        ((time hν hv ht s).continuous.comp J.continuous)) ?_ (by simp) ?_ ?_ x
    · rintro ⟨n,p⟩
      change J (timePhase s (shift p (X n))) = time hν hv ht s (J (shift p (X n)))
      rw [phase_shift,hj,hj]
      dsimp only
      rw [Complex.ofReal_add,time_add hν hv ht (by simp) (by simp)]
      rfl
    · intro y w hy hw
      rw [map_add,map_add,map_add,map_add,hy,hw]
    · intro c y hy
      rw [map_smul,map_smul,map_smul,map_smul,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
