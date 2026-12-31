module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Scale.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Physical
import Mathlib.Tactic.Linarith

/-! Dilation on the physical plane, with the same column and
surface used for time and opposite time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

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


open Axis.Purity.Insert (germ_local germ_real germ_conserved)
open Equator.Loop.Time.Light.Plane (localNet)

set_option maxHeartbeats 1500000 in
theorem scale_plate {r b q : ℝ} {A : H →L[ℂ] H}
    (hr : 0 < r) (hb : 0 < b) (hq : 2*r ≤ q) (hA : Annular G₀ U₀ V L₀ r b A)
    {z : H} (hz : z ∈ orbit U₀) :
    (∫ y : ℂ, plateAt q y • (y.re • jump (germ hW X) z A Ω 1 y +
      y.im • jump (germ hW X) z A Ω 2 y)) =
      Complex.I * ⟪z,deriv (fun t => L₀ t (A Ω)) 0⟫_ℂ := by
  have hplane (D : Set ℂ) (ho : IsOpen D) :
      UniqueCFT.Entropy.Pulse.planeNet (G₀).net D = localNet hν (nested_le U hW) g.tends D :=
    (Axis.Trace.actual_grid hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale).plane ho
  exact scale (G := G₀) (l := L₀) («V» := V) (r := r) (q := q) (germ hW X) (travel_shift _) (plane_commute hν hW g.tends)
    (plane_clock hν hW g.tends) (plane_symm hν hW g.tends)
    (germ_conserved hW X) (germ_local hW X) (germ_real hW X)
    (space_regions d.space hplane) (Inversion.identity c hn hW d X hc).region
    hr (by linarith only [hr,hq]) hA hz (Inversion.moving_plate c hn hW d X hc hr hb hq hA hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
