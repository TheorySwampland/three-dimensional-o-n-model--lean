module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate.Spread
import Mathlib.Tactic.Positivity

/-! On the physical grid the quadratic plate reads the opposite
time generator against every smooth vector. The equality holds
throughout a neighborhood of the central time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

namespace Plate.Identity

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open WallFilter.Plane (Annular Region opposite)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H}
    {G : Ground H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {v z : H} {r b d e q : ℝ}
    {g : Germ R p (Fin 3)}

local notation "U₀" => time R
local notation "Ω₀" => G.vacuum


theorem moving (h : Identity (l := l) G V g) (hr : 0 < r) (hb : 0 < b)
    (hq : 2*r ≤ q) (hA : Annular G U₀ V l r b A) (hz : z ∈ orbit U₀) :
    Trace.Scale.mass q (Trace.current g z A Ω₀) =ᶠ[𝓝 (0:ℝ)]
      fun t => ⟪z,trajectory R V (A Ω₀) t⟫_ℂ := by
  refine spread g h.shift h.commute h.clock h.symmetric h.region hr hb hq hA ?_ hz
  intro d₁ b' A' B hA' hd hb' hs hB
  exact h.formula (by positivity) (by positivity) hq hA' hd hb' hs hB

theorem central (h : Identity (l := l) G V g) (hr : 0 < r) (hb : 0 < b)
    (hq : 2*r ≤ q) (hA : Annular G U₀ V l r b A) (hz : z ∈ orbit U₀) :
    (∫ y, (plateAt q y * ‖y‖^2) • Trace.jump g z A Ω₀ 0 y) =
      ⟪z,energy (opposite U₀ V) (A Ω₀)⟫_ℂ := by
  have hh := (h.moving hr hb hq hA hz).eq_of_nhds
  rw [trajectory,neg_zero,h.region.group.zero] at hh
  exact hh

end Plate.Identity

open Critical MeasureTheory Filter NonGaussian
open Axis.Purity.Insert (Grid Column)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le origin)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Thermal.Dose.Transport.Physical (inverse inversion scaling)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (X : Column g)

local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le U hW) g.tends
local notation "V" => inverse (inversion d.speed) Θ (scaling d.speed) 0
local notation "R" => travel (translation hν hW g.tends)


open Critical.Interaction
open Axis.Purity.Insert (germ)
open WallFilter.Plane (Annular opposite)

variable {g} (hc : Conformal (Equator.Magnetic.kernel g.Q) X.Δ)

local notation "G₀" => Planar.Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn
  g.large hW g.speed g.scale
local notation "L₀" => scaling d.speed
local notation "U₀" => time R

include hc

set_option maxHeartbeats 900000 in
theorem moving_plate {r b q : ℝ} {A : H →L[ℂ] H}
    (hr : 0 < r) (hb : 0 < b) (hq : 2*r ≤ q) (hA : Annular G₀ U₀ V L₀ r b A)
    {z : H} (hz : z ∈ orbit U₀) :
    Trace.Scale.mass q (Trace.current (germ hW X) z A Ω) =ᶠ[𝓝 (0:ℝ)]
      fun t => ⟪z,Plate.trajectory R V (A Ω) t⟫_ℂ :=
  (identity c hn hW d X hc).moving hr hb hq hA hz

set_option maxHeartbeats 900000 in
theorem special_plate {r b q : ℝ} {A : H →L[ℂ] H}
    (hr : 0 < r) (hb : 0 < b) (hq : 2*r ≤ q) (hA : Annular G₀ U₀ V L₀ r b A)
    {z : H} (hz : z ∈ orbit U₀) :
    (∫ y, (plateAt q y * ‖y‖^2) • Trace.jump (germ hW X) z A Ω 0 y) =
      ⟪z,energy (opposite U₀ V) (A Ω)⟫_ℂ :=
  (identity c hn hW d X hc).central hr hb hq hA hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
