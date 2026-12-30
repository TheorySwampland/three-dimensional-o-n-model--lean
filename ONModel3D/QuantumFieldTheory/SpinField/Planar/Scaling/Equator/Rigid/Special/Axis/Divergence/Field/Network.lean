module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Wedge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Dense
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The spectrum of the primitive gives a local vector for each derivative
of a real test supported in an open region. -/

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
open Margin (location)
open NonGaussian.Harmonic.Spectrum (Law)
open Turn (Event)
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open Radial (cell spread_closed translate_moves lower location_add location_lower)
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

/-- Derivatives of the scalar primitive belong to the physical local spaces. -/
theorem flux_network (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hA : 0 ≤ A) (hw : Radial.Form τ R 𝒲)
    {σ : Measure EnergyPoint} [SFinite σ] {P : Point 2 → ℝ} (hσ : Law P σ) (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, J (Embedding.packet hσ z) = Radial.primitive 𝒲 (z.1.val,z.2))
    {m c : ℝ} (hm : 0 < m) (hcap : σ.map Prod.fst ≤ ENNReal.ofReal c • Spectral.weight m) :
    InNet 𝒢 J := by
  intro O ho f e v hf hc hv hs
  have hh : Continuous (location 0) := by
    unfold location ofSpaceTime
    fun_prop
  obtain ⟨δ,hδ,he'⟩ := hc.isCompact.exists_thickening_subset_open (ho.preimage hh) hs
  let ε (l : ℕ) := δ/3 * (1 / ((l:ℝ) + 1))
  have hε (l : ℕ) : 0 < ε l := by unfold ε; positivity
  have hε' (l : ℕ) : 3 * ε l ≤ δ := by
    have h : 1 / ((l:ℝ) + 1) ≤ 1 := one_div_le_one_div_of_le one_pos
      (le_add_of_nonneg_left (Nat.cast_nonneg l)) |>.trans_eq (by norm_num)
    have := mul_le_mul_of_nonneg_left h hδ.le
    unfold ε
    linarith
  have htε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ/3)
  choose φ hφ hφc hφs h₀ h₁ M hM hg using fun l => Radial.exists_bump (hε l)
  have hC := time_clock hν hV (ht.mono_left hu)
  have hR := shifts hν hV (ht.mono_left hu)
  refine Radial.spread_dense hw hC hR hσ J hJ hm hcap (network 𝒢 O) hf hc e hv
    φ hφ hφc h₀ h₁ htε hφs fun l u hu' => ?_
  have hlocal := flux_cell r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hA hw hσ J hJ
    (hε l) (hφ l) (hφc l) (hφs l) (hM l) (hg l) e hu'
  refine spread_closed (translate_moves hC hR) hf.continuous hc _ fun y hy =>
    network_move hν hS ha hl hn hu hV ht he (fun x hx => ?_) hlocal
  have hx' : ‖lower x‖ < 3 * ε l := mem_ball_zero_iff.mp hx
  rw [← location_lower x,← location_add]
  apply he'
  refine Metric.mem_thickening_iff.mpr ⟨y,hy,?_⟩
  rw [dist_eq_norm,add_sub_cancel_right]
  exact hx'.trans_le (hε' l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
