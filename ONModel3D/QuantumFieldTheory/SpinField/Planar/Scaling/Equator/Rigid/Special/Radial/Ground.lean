module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Implements
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Region
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Physical
import Mathlib.Tactic.NormNum

/-! On a realizing grid, normalization on bounded magnetic operators fixes
the translation charge on every sector of the physical net. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Critical Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time
open Light.Plane (nested_le origin localNet Hilbert)
open Light.Symmetry (stabilizer mem_stabilizer ambient Magnetic)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Axis.Dilation (Space Speed Dilates dilation)
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure Q π X (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)
local notation "H" => Hilbert hν (nested_le U hW) (ht.mono_left hu)
local notation "J" => j r hν hS ha hl hn hu (nested_le U hW) ht he
local notation "G" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => translation hν hW (ht.mono_left hu)
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "R" => travel T
local notation "κ" => (fun a : ℝ => Light.Plane.time hν v₀ τ ((a:ℂ) * Complex.I))
local notation "K" => plane_commute hν hW τ
local notation "c" => plane_clock hν hW τ

/-- A normalization on the magnetic subspace of a realizing grid suffices. -/
theorem ground_of_normalized (hp : p ≠ 0) {V : ℝ → Motion H} (hV : Space G T V)
    (h : Speed G T) (hD : Dilates G T (dilation h.future)) (g : Germ R κ (Fin 3))
    (hd : g.Conserved (travel_shift T) K) (hg : g.Local (sided N)) (hr : g.Real)
    (hu' : ∀ k a, 0 < a → Symmetric N J (g.op k a a))
    (hscale : ∀ s k a, 0 < a → ∀ v, dilation h.future s (g.op k a a v) =
      Real.exp s^3 • g.op k (Real.exp s * a) (Real.exp s * a) (dilation h.future s v))
    (hnorm : ∀ V : Motion H, Dilation g (fun b => (G).net.alg (near b)) Ω V 2 →
      Regions R (sided N) Ω (fun b => (G).net.alg (near b)) (fun b => (G).net.alg (far b)) →
      g.Normalized (travel_shift T) K c Ω (fun b => (G).net.alg (near b)) (fun b => (G).net.alg (far b)) (Set.range J))
    {b : ℝ} (hb : 0 < b) {A : H →L[ℂ] H}
    (hA : A ∈ smooth (time R) ((G).net.alg (near b))) (v : orbit (time R)) :
    derive (time R) A v = (g.heated (travel_shift T) K).field c (window b hb)
      ⟨A v,smooth_orbit hA v.property⟩ - A ((g.heated (travel_shift T) K).field c (window b hb) v) := by
  have m := Recovery.Plane.Arm.Magnetic.magnetic r hν hS ha hl hn hu hW ht he
  have f := Lower.Frame.physical r hν hS ha hl hn hu hW ht he hp
  have hplane (D : Set ℂ) (ho : IsOpen D) :
      UniqueCFT.Entropy.Pulse.planeNet (G).net D = N D :=
    (Axis.Trace.actual_grid hν hS ha hl hn hu hW ht he).plane ho
  have h₂ := space_dilation hD g (Real.log 2) (hscale _)
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at h₂
  exact g.implements_of_normalized hd hg hr (plane_symm hν hW τ) (travel_shift T).time_group (travel_shift T).time_strong
    (space_fixed hV)
    (space_regions hV hplane) (space_nested hV hplane) m (ambient hν hS ha hl hn hu hW ht he) f
    (fun u => ⟨fun y => translation_symmetric r hν hS ha hl hn hu hW ht he m (place y) u,
      fun k a ha => hu' k a ha u⟩) h₂
    (dilation_symmetric r hν hS ha hl hn hu hW ht he m h.future (Real.log 2))
    (hnorm _ h₂ (space_regions hV hplane)) hb hA v

/-- The charge of a dimension three symmetric conserved germ with magnetic
normalization equals the time derivative on the physical Hilbert space. -/
theorem ground_implements (hp : p ≠ 0) {V : ℝ → Motion H} (hV : Space G T V)
    (h : Speed G T) (hD : Dilates G T (dilation h.future)) (g : Germ R κ (Fin 3))
    (hd : g.Conserved (travel_shift T) K) (hg : g.Local (sided N)) (hr : g.Real)
    (hu' : ∀ k a, 0 < a → Symmetric N J (g.op k a a))
    (hscale : ∀ s k a, 0 < a → ∀ v, dilation h.future s (g.op k a a v) =
      Real.exp s^3 • g.op k (Real.exp s * a) (Real.exp s * a) (dilation h.future s v))
    {F : Set (H →L[ℂ] H)}
    (hF : ∀ A ∈ F, ∃ b, 0 < b ∧ A ∈ (G).net.alg (near b) ∧ ∀ q ≥ b, g.Flux A Ω q)
    (hspan : Set.range J ⊆ closure (Submodule.span ℂ ((fun A : H →L[ℂ] H => A Ω) '' F) : Set H))
    {b : ℝ} (hb : 0 < b) {A : H →L[ℂ] H}
    (hA : A ∈ smooth (time R) ((G).net.alg (near b))) (v : orbit (time R)) :
    derive (time R) A v = (g.heated (travel_shift T) K).field c (window b hb)
      ⟨A v,smooth_orbit hA v.property⟩ - A ((g.heated (travel_shift T) K).field c (window b hb) v) := by
  refine ground_of_normalized r hν hS ha hl hn hu hW ht he hp hV h hD g hd hg hr hu' hscale
    (fun _ d hO => g.normalized_of_family hd hg hO (travel_shift T).time_strong
      (fun a ha => Light.Plane.time_origin hν v₀ τ (by simpa using ha.le)) d hF hspan) hb hA v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
