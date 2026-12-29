module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Symbol
import UniqueCFT.Field.Spectrum.Gram

/-! The physical clock and the plane readings determine a unique
copy of the one-leg spectrum inside the vacuum Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Filter Set MeasureTheory Complex Margin
open Critical.Rotation (EnergyPoint Plane)
open Equator.Loop.Time.Light (Index mesh)
open Equator.Loop.Time.Light.Plane (Hilbert time time_add time_star time_zero time_continuous
  time_holomorphic)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ}
    {V : Ultrafilter Index} {t : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν}
    {hv : (V : Filter Index) ≤ mesh U} {ht : Tendsto t U atTop}
    {σ : Measure EnergyPoint}

open NonGaussian.Harmonic.Spectrum (Law energy)
open Turn (Event origin)
open UniqueCFT.GNS.Spectrum.Wick (SameGram)
open UniqueCFT.Modular.Inclusion (Ground)

def HeatPairs (σ : Measure EnergyPoint) (Z : ℕ → Plane → Hilbert hν hv ht) : Prop :=
  ∀ (n m : ℕ) (x y : Plane) (s : ℝ), 0 < s →
    ⟪Z n x,time hν hv ht (s * I) (Z m y)⟫_ℂ =
      ∫ z, (Reading.heat s z : ℂ) * (conj (symbol n (0,x) z) * symbol m (0,y) z) ∂σ

variable {P : QFTInfra.Foundation.Point 2 → ℝ} {Z : ℕ → Plane → Hilbert hν hv ht}

theorem HeatPairs.mem (hh : HeatPairs σ Z) (h : Law P σ) (n : ℕ) :
    MemLp (spatialFactor n) 2 σ := by
  refine plane_mem (x := Z n 0) h (continuous_spatial n) ⟨1,norm_spatialFactor_le n⟩ ?_
  intro s hs
  simpa only [symbol_zero] using hh n n 0 0 s hs

theorem HeatPairs.gram (hh : HeatPairs σ Z) (h : Law P σ)
    {X : ℕ → Lp ℂ 2 σ} (hX : ∀ n, ⇑(X n) =ᵐ[σ] spatialFactor n) :
    SameGram (fun i : ℕ × Event => shift i.2 (X i.1))
      (fun i => time hν hv ht i.2.1 (Z i.1 i.2.2)) := by
  have he (n : ℕ) (p : Event) : ⇑(shift p (X n)) =ᵐ[σ] symbol n p := by
    filter_upwards [shift_apply p (X n),hX n] with z hz h'
    rw [hz,h',symbol]
  rintro ⟨n,p⟩ ⟨m,q⟩
  have hi : Integrable (fun z => conj (symbol n (0,p.2) z) * symbol m (0,q.2) z) σ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (shift (0,p.2) (X n)) (shift (0,q.2) (X m))).congr ?_
    filter_upwards [he n (0,p.2),he m (0,q.2)] with z h₁ h₂
    rw [h₁,h₂,RCLike.inner_apply,mul_comm]
  refine (time_pair (energy h.cone) hi (hh n m p.2 q.2) p.1 q.1).trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he n p,he m q] with z hz hz'
  rw [hz,hz',symbol_times,RCLike.inner_apply,mul_comm]

theorem HeatPairs.local (hh : HeatPairs σ Z) (h : Law P σ)
    {G : Ground (Hilbert hν hv ht)}
    (hl : ∀ U : Region, IsOpen U → ∀ n (p : Event),
      (∀ x ∈ tsupport (bump n p.2), location 0 (p.1,x) ∈ U) →
      time hν hv ht p.1 (Z n p.2) ∈ Vacuum.network G U) :
    ∃ J : Lp ℂ 2 σ →ₗᵢ[ℂ] Hilbert hν hv ht, Crossing.InNet G J := by
  have := h.locallyFinite
  let X (n : ℕ) := (hh.mem h n).toLp _
  have hX (n : ℕ) : ⇑(X n) =ᵐ[σ] spatialFactor n := (hh.mem h n).coeFn_toLp
  have hg := hh.gram h hX
  have hd := total (h.cone.mono fun _ hz => hz 0) hX
  refine ⟨hg.isometry hd,inNet hX ?_⟩
  intro U ho n p hp
  rw [show hg.isometry hd (shift p (X n)) = _ from hg.isometry_apply hd (n,p)]
  exact hl U ho n p hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
