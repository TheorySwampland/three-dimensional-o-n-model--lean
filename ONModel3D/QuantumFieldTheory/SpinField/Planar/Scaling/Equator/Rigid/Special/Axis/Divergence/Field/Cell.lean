module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Room
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Locality of the derivative of a Gevrey test near the origin. We take
the quotient by the real local space of a slightly larger cell. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open Critical.Rotation (EnergyPoint Plane)
open Light.Plane (rectangle)
open NonGaussian.Harmonic.Spectrum (Law)
open Turn (Event)
open Local (spread Gevrey times)
open Radial (cell cell_move spread_closed translate_moves)
open Vacuum (network)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "E" => Light.Plane.Hilbert hν (nested_le U hV) (ht.mono_left hu)
local notation "τ" => Light.Plane.time hν (nested_le U hV) (ht.mono_left hu)
local notation "Ω" => Light.Plane.origin hν (nested_le U hV) (ht.mono_left hu)
local notation "R" => plane hν hV (ht.mono_left hu)

variable {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)} {A η d B : ℝ}

local notation "𝒢" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hV ht he
local notation "𝒲" => flux r hν hS ha hl hn hu hV ht he W Y k hk A

private theorem small_rectangle {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℂ, (∀ z ∈ rectangle a b, ‖z‖ < δ) ∧
      ∀ y : Plane, ‖y‖ < δ/4 → Slice.chart y ∈ rectangle a b := by
  refine ⟨⟨-(δ/4),-(δ/4)⟩,⟨δ/4,δ/4⟩,fun z hz => ?_,fun y hy => ?_⟩
  · have h₁ : |z.re| ≤ δ/4 := abs_le.mpr ⟨hz.1.1,hz.2.1⟩
    have h₂ : |z.im| ≤ δ/4 := abs_le.mpr ⟨hz.1.2,hz.2.2⟩
    exact (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith only [h₁,h₂,hδ])
  · have h (i : Fin 2) : |y i| ≤ δ/4 := (PiLp.norm_apply_le y i).trans hy.le
    exact ⟨⟨(abs_le.mp (h 1)).1,(abs_le.mp (h 0)).1⟩,⟨(abs_le.mp (h 1)).2,(abs_le.mp (h 0)).2⟩⟩

/-- A derivative with good time bounds gives a local vector in a cell of triple radius. -/
theorem flux_cell (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hA : 0 ≤ A) (hw : Radial.Form τ R 𝒲)
    {σ : Measure EnergyPoint} [SFinite σ] {P : Point 2 → ℝ} (hσ : Law P σ) (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, J (Embedding.packet hσ z) = Radial.primitive 𝒲 (z.1.val,z.2))
    {δ : ℝ} (hδ : 0 < δ) {φ : Event → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : ∀ p ∈ tsupport φ, ‖p‖ ≤ δ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hg : ∀ i, Gevrey (fun j => ∫ q, |times (along (Radial.direction i) φ) j q|) A₀)
    (e : Event) {v : Lp ℂ 2 σ} (hv : ⇑v =ᵐ[σ] transform (along e φ)) :
    J v ∈ network 𝒢 (cell (3*δ)) := by
  let L := network 𝒢 (cell (3*δ))
  have : IsClosed (L.toSubmodule : Set E) := L.isClosed
  let Φ : E →L[ℝ] E ⧸ L.toSubmodule := L.toSubmodule.mkQL
  have hΦ (x : E) : ‖Φ x‖ ≤ ‖x‖ := Submodule.Quotient.norm_mk_le _ x
  have hC := time_clock hν hV (ht.mono_left hu)
  have hR := shifts hν hV (ht.mono_left hu)
  have hsrc := flux_source r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ
  let κ := η/60
  have hκ : 0 < κ := div_pos K.rate (by norm_num)
  have hb : Tendsto (fun ε : Spacing => ε.val^κ) widths (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨widths_rate hκ,.of_forall fun ε => Real.rpow_pos_of_pos ε.property κ⟩
  refine (Submodule.Quotient.mk_eq_zero L.toSubmodule).mp
    (hsrc.vanish hw hC hR hσ J hJ hφ hc e hv Local.order Φ hb fun i j => ?_)
  obtain ⟨a',b',hout,hin⟩ := small_rectangle hδ
  have hf := along_smooth hφ (Radial.direction i)
  have hfc := along_compact hc (Radial.direction i)
  refine tendsto_map'_iff.mpr (component_vanish r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hA
    (by positivity : 0 < δ/4) hin hf hfc hA₀ (hg i) (half_pos hδ) Φ hΦ ?_ hκ (by unfold κ; linarith) i j)
  intro m D u c hD hu'
  refine (Submodule.Quotient.mk_eq_zero L.toSubmodule).mpr
    (spread_closed (translate_moves hC hR) hf.continuous hfc L fun q hq => ?_)
  have hq' := hs q (along_support φ (Radial.direction i) hq)
  have hlocal := placed_network hν hS ha hl hn hu hV ht he (δ' := 2*δ)
    (by linarith only [hδ] : δ/2 + δ ≤ 2*δ) hout hD hu' c
  exact network_move hν hS ha hl hn hu hV ht he
    (fun x hx => cell_move hx (by linarith only [hq'])) hlocal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
