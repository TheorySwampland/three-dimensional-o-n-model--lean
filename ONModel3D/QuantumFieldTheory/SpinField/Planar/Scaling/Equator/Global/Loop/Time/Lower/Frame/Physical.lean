module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply.Reset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Sector.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Record.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Frame

/-! Measurable frames for the magnetic multipliers of the physical net at every critical cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization space vacuum)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G
      (fun i => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)
local notation "J" => j r hν hS ha hl hn hu (nested_le U hW) ht he
local notation "D₀" => net (Light.Plane.realize hν (nested_le U hW) (ht.mono_left hu)) N J

include r hν hS ha hl hn hu hW ht he in
/-- The physical two-hole theorem and wedge duality supply every many-hole chart. -/
theorem supply (hp : p ≠ 0) : Supply Ω N D₀ J where
  resets g _ hv _ hI hIc _ _ hX hY bX bY hXc hYc hd :=
    Planar.Recovery.Plane.Arm.Product.Physical.resetting r hν hS ha hl hn hu hW ht he
      (holes_physical r hν hS ha hl hn hW ht he (g := g) hv hI hIc hX hY bX bY hXc hYc hd)
  exchange := exchange_physical r hν hS ha hl hn hu hW ht he hp

/-- Vectors outside the magnetic image are moved uniformly by magnetic multipliers
that act locally inside arbitrarily large squares. -/
theorem physical (hp : p ≠ 0) : Light.Symmetry.Frames Ω N J D₀ :=
  (supply r hν hS ha hl hn hu hW ht he hp).frames (sector r hν hS ha hl hn hu hW ht he)
    fun hr hb hdb hrR hz hY _ hE _ hX hv =>
      annular_split r hν hS ha hl hn hu hW ht he hr hb hdb hrR hz hY hE hX hv

/-- Every critical cluster law has separating magnetic frames on all its realizing grids. -/
theorem separated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) (Q : FieldLaw 2) :
    Equator.Rigid.Special.Axis.MagneticNet.Separated hν hS p Q := by
  intro t ht hl hn ρ hρ π X r U hu W hW
  exact physical r hν hS (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht) hl hn hu hW ht
    (fun n => Real.exp_neg (t n)) hp

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
