module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Probe
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Represent the same complex response by real vacuum rows on arbitrarily close enlargements of either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Echo


open Critical Critical.Interaction Filter MeasureTheory Set Real
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Scalar (Test Placement)
open scoped Topology InnerProductSpace Matrix

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {c Δ A s R θ : ℝ}
    {G : Ground H} {U : Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    {d : Scalar.Law Q c Δ} {a b : Test Q c} {w : ℂ}

open Metric
open Fast (vector)
open Scalar (generators generated Acts)
open Cap.Cross (Leg)
open Disk (pole circle_pos)

variable {B D : VonNeumannAlgebra H} {Ω x z : H} {V : Motion H} {K : Submodule ℂ H} {C : ℝ}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
local notation "L" => generated (generators j c)

open Read.Mix (direction norm_direction)
variable {α : ℂ} {q : ℝ}

open Arc (Supply path)
open Refined.Dyadic (step)
open Cap.Window (innerForm outerForm)
local notation "M" => placed (planeNet G.net) s

variable {p₀ : ℂ} {κ b₀ δ i o t : ℝ}

structure Two (M₀ : Set ℂ → VonNeumannAlgebra H) (j : space Q →ₗᵢ[ℂ] H)
    (Ω : H) (p : ℂ) (b : ℝ) (W : Test Q c → ℂ) : Prop where
  inside : ∀ r : ℝ, b < r → Represents j (M₀ (ball p r)) Ω W
  outside : ∀ r : ℝ, 0 < r → r < b → Represents j (M₀ (ball p r)).commutant Ω W

variable [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k)
    (h : Supply G j d) (m : Refined.Surface.State G x s) (hr : Read.Dyadic.Regional G)

include hν hS hp hQ hn hΔ g h m hr

theorem opposite (hΩ : ‖G.vacuum‖ = 1)
    (hg : Disk.Reflections d.scales d.conformal d.plane G j)
    (j' : Pair M κ p₀ b₀ δ i o) (l : ℕ → ℝ) :
    amplitude j G.vacuum (innerForm M G.vacuum κ l p₀ b₀ i o) (c := c) =
      amplitude j G.vacuum (outerForm M G.vacuum κ l p₀ b₀ i o) (c := c) := by
  funext a
  have hs := m.scale
  obtain ⟨C,hC⟩ := Tangent.compact hν hS hp hQ hn hΔ g h m.net a (s*6)
  obtain ⟨D,hD⟩ := Tangent.outer hν hS hp hQ hn hΔ g h m.net m.circles hg a
    (s • p₀) (mul_pos hs j'.cuts.pos)
  have h₁ : Fast.Ready (M (ball 0 6)) G.vacuum (vector j a) C := by
    rw [Scalar.position hs,smul_zero]
    exact hC
  have h₂ : Fast.Ready (M (ball p₀ i)).commutant G.vacuum (vector j a) D := by
    rw [Scalar.position hs]
    exact hD
  have hl : M (ball p₀ o) ≤ M (ball 0 6) :=
    ((m.net.placed hs).planar.isotone j'.room).trans
      (Quest.room (m.net.placed hs) j'.target.ratio).inside
  have h₃ : Tangent.Both (M (ball p₀ i)) (M (ball p₀ o)) (vector j a) G.vacuum :=
    ⟨Tangent.mono (Tangent.rate h₁.prepares) hl,Tangent.rate h₂.prepares⟩
  rw [amplitude,amplitude,same m hr hΩ j' h₁.unit h₃]

local notation "P" => M (ball 0 6)

theorem two [(generated (generators j c)).HasOrthogonalProjection]
    (hlo : 1/2 < Δ) (f : Reservoir.Charts M G.vacuum U L q) (hc : Cross.Full g.half)
    (hx : ‖x‖ = 1) (ho : Refined.Reading.Ordinary M x G.vacuum κ)
    (ht : 0 < t) (ha : Select.Aligned κ t (ball p₀ b₀))
    {u : Cyclic P G.vacuum} {v : Cyclic (P).commutant G.vacuum}
    (hp' : ∀ z ∈ generators j c, polar (standard u v) z ∈ L)
    (hg : Disk.Reflections d.scales d.conformal d.plane G j)
    (hw : Quest.Common M L u v κ t p₀ b₀ z)
    (hj : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ i o, Pair M κ p₀ b₀ δ i o)
    (hP : Pair M κ p₀ b₀ δ i o) :
    Two M j G.vacuum p₀ b₀ (amplitude j G.vacuum
      (innerForm M G.vacuum κ (step t) p₀ b₀ i o) (c := c)) := by
  have hK : G.vacuum ∈ L := Scalar.basic ⟨Scalar.empty Q c,by simp only [Scalar.empty_wave,g.unit]⟩
  have hh := Arc.one hν hS hp hQ hn d hΔ
  have hs := Rail.rings m.net m.circles hr m.scale
  have hd := (Read.Dyadic.detects m.net m.circles hr).placed m.scale
  have he {δ' i' o'} (hP' : Pair M κ p₀ b₀ δ' i' o') :
      amplitude j G.vacuum (innerForm M G.vacuum κ (step t) p₀ b₀ i o) (c := c) =
      amplitude j G.vacuum (innerForm M G.vacuum κ (step t) p₀ b₀ i' o') (c := c) := by
    funext a
    rw [amplitude,amplitude,constant hν hS hp hQ hn hΔ g h hlo m hr f hc hx ho ht ha hp' hw hP hP']
  constructor
  · intro r hR
    obtain ⟨δ',⟨i',o',g'⟩,hδ'⟩ := (hj.and (Ioo_mem_nhdsGT
      (div_pos (sub_pos.mpr hR) (by norm_num : (0:ℝ)<64)))).exists
    rw [he g']
    exact represents hK ((Signal.sides f hs hd m hx ho g' ht ha).1 r
      (by linarith only [hδ'.2,g'.right.2])) hh
  intro r h0 hR
  obtain ⟨δ',⟨i',o',g'⟩,hδ'⟩ := (hj.and (Ioo_mem_nhdsGT
    (div_pos (sub_pos.mpr hR) (by norm_num : (0:ℝ)<64)))).exists
  rw [he g',opposite hν hS hp hQ hn hΔ g h m hr f.vacuum hg g']
  exact represents hK ((Signal.sides f hs hd m hx ho g' ht ha).2 r h0
    (by linarith only [hδ'.2,g'.left.2])) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Echo
end
