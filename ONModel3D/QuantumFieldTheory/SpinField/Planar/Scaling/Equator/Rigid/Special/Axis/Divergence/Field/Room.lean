module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Covariance
import Mathlib.Tactic.Linarith

/-! Translations move the real local spaces of the physical net. Products of
elements of a small rectangle at small real times give vectors which are
local in a cell around the origin. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Critical.Rotation (Plane)
open Equator.Loop.Time
open Light.Plane (rectangle localNet nested_le Hilbert)
open Local (placed spread)
open Margin (location)
open Radial (translate_moves translate_add cell_open cell_move slice_cell spread_closed location_add)
open Turn (Event)
open Vacuum (network)
open UniqueCFT.Geometry.Wedge (Point)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter (ℕ × ℕ)} (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "E" => Hilbert hν (nested_le U hV) (ht.mono_left hu)
local notation "τ" => Light.Plane.time hν (nested_le U hV) (ht.mono_left hu)
local notation "Ω" => Light.Plane.origin hν (nested_le U hV) (ht.mono_left hu)
local notation "R" => plane hν hV (ht.mono_left hu)
local notation "𝒰" => Radial.translate τ R
local notation "𝒢" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hV ht he

theorem translate_op (p : Event) : 𝒰 p =
    (Recovery.Plane.Cone.Physical.translation hν hV (ht.mono_left hu)).op (location 0 p) := by
  have h : location 0 p = Lower.Surface.slice p.1 (Slice.chart p.2) := by
    simp [location,Lower.Surface.slice,Slice.chart]
  rw [h,Recovery.Plane.Cone.Physical.translation_slice]
  have hc := (shifts hν hV (ht.mono_left hu)).clock p.2 (z := (p.1:ℂ)) (by simp)
  exact hc.eq.symm

theorem net_move {S₁ S₂ : Set Point} {p : Event} (h : ∀ x ∈ S₁, x + location 0 p ∈ S₂) {B : E →L[ℂ] E}
    (hB : B ∈ (𝒢).net.alg S₁) : 𝒰 p * B * 𝒰 (-p) ∈ (𝒢).net.alg S₂ := by
  have h₁ := (Lower.Surface.Spatial.covariant (Recovery.Plane.Cone.Physical.spatial hν hV (ht.mono_left hu))
    (Recovery.Plane.Physical.generation hν hS ha hl hn hu hV ht he).generated (location 0 p) S₂ B).mp
      ((𝒢).net.mono (fun x hx => h x hx) hB)
  have h₂ : location 0 (-p) = -location 0 p := by
    have h₃ := location_add p (-p)
    rw [add_neg_cancel] at h₃
    have h₄ : location 0 (0 : Event) = 0 := by simp [location,UniqueCFT.Geometry.Wedge.ofSpaceTime]
    rw [h₄] at h₃
    exact (neg_eq_of_add_eq_zero_right h₃.symm).symm
  rw [translate_op hν hu hV ht p,translate_op hν hu hV ht (-p),h₂]
  exact h₁

theorem translate_star (p : Event) : star (𝒰 p) = 𝒰 (-p) := by
  have hR := shifts hν hV (ht.mono_left hu)
  have hC := time_clock hν hV (ht.mono_left hu)
  have h₁ := hC.adjoint (z := (p.1:ℂ)) (by simp)
  rw [Complex.conj_ofReal] at h₁
  rw [Radial.translate,star_mul,hR.adjoint,← h₁]
  have h₂ := hR.clock (-p.2) (z := -(p.1:ℂ)) (by simp)
  rw [h₂.eq,Radial.translate]
  simp

theorem network_move {S₁ S₂ : Set Point} {p : Event} (h : ∀ x ∈ S₁, x + location 0 p ∈ S₂) {x : E}
    (hx : x ∈ network 𝒢 S₁) : 𝒰 p x ∈ network 𝒢 S₂ := by
  refine closure_minimal ?_ ((network 𝒢 S₂).isClosed.preimage (𝒰 p).continuous) hx
  rintro _ ⟨B,hB,hs,rfl⟩
  have h₁ := net_move hν hS ha hl hn hu hV ht he h hB
  have hs' : IsSelfAdjoint (𝒰 p * B * 𝒰 (-p)) := by
    rw [IsSelfAdjoint,star_mul,star_mul,hs.star_eq,translate_star hν hu hV ht p,translate_star hν hu hV ht (-p),neg_neg,mul_assoc]
  have hf : 𝒰 (-p) Ω = Ω := by
    rw [translate_op hν hu hV ht (-p)]
    exact Recovery.Plane.Cone.Physical.translation_vacuum hν hV (ht.mono_left hu) _
  have h₂ := UniqueCFT.Modular.selfAdjoint_mem h₁ hs' (𝒢).vacuum
  have h₃ : (𝒰 p * B * 𝒰 (-p)) (𝒢).vacuum = 𝒰 p (B (𝒢).vacuum) :=
    congrArg (fun u => 𝒰 p (B u)) hf
  rw [h₃] at h₂
  exact h₂

/-- Small products are local in a cell. -/
theorem placed_network {δ h₀ δ' : ℝ} (hδ : h₀ + δ ≤ δ') {e f : ℂ} (hr : ∀ y ∈ rectangle e f, ‖y‖ < δ) {m : ℕ}
    {B : Fin m → E →L[ℂ] E} (hB : ∀ i, B i ∈ localNet hν (nested_le U hV) (ht.mono_left hu) (rectangle e f))
    {u : Fin m → ℝ} (hu' : ∀ i, |u i| ≤ h₀) (c : ℂ) :
    (c • placed τ B u) Ω + star (c • placed τ B u) Ω ∈ network 𝒢 (Radial.cell δ') := by
  have h₁ (i : Fin m) : B i ∈ (𝒢).net.alg (Radial.cell δ) := by
    have h : localNet hν (nested_le U hV) (ht.mono_left hu) (Metric.ball 0 δ) ≤ (𝒢).net.alg (Radial.cell δ) := by
      refine Lower.Surface.open_compatible (M := localNet hν (nested_le U hV) (ht.mono_left hu))
        (Recovery.Plane.Cone.Physical.translation hν hV (ht.mono_left hu))
        (Recovery.Plane.Physical.generation hν hS ha hl hn hu hV ht he).generated
        (Metric.isOpen_ball (x := (0:ℂ)) (ε := δ)) (cell_open δ) ?_
      rintro _ ⟨y,hy,rfl⟩
      rw [← Lower.Surface.slice_zero]
      exact slice_cell (mem_ball_zero_iff.mp hy)
    exact h (Light.Plane.localNet_mono hν (nested_le U hV) (ht.mono_left hu) (fun y hy => mem_ball_zero_iff.mpr (hr y hy)) (hB i))
  have h₂ (i : Fin m) : τ (u i:ℂ) * B i * τ (-(u i:ℂ)) ∈ (𝒢).net.alg (Radial.cell δ') := by
    have h₃ := net_move hν hS ha hl hn hu hV ht he (S₁ := Radial.cell δ) (S₂ := Radial.cell δ') (p := (u i,0)) (fun x hx => cell_move hx (by
      have : ‖((u i,0) : Event)‖ = |u i| := by simp [Prod.norm_def]
      linarith only [this,hu' i,hδ])) (h₁ i)
    have h₀ (s : ℝ) : 𝒰 (s,0) = τ (s:ℂ) := by
      simp only [Radial.translate,(shifts hν hV (ht.mono_left hu)).zero,mul_one]
    have h₄ : -((u i,0) : Event) = (-(u i),0) := by simp
    rw [h₄,h₀,h₀,Complex.ofReal_neg] at h₃
    exact h₃
  have h₃ : placed τ B u ∈ (𝒢).net.alg (Radial.cell δ') := by
    refine list_prod_mem fun A hA => ?_
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hA
    exact h₂ i
  exact (UniqueCFT.Modular.split_vacuum (((𝒢).net.alg (Radial.cell δ')).smul_mem h₃ c) (𝒢).vacuum).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
