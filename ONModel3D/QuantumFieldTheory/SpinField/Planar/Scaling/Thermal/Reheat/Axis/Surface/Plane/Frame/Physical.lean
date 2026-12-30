module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame.Reset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply.Frame

/-! Physical resets for two separated holes generate all the
finite frames. Only the exchange identity for the magnetic
projection is needed from the ambient spacetime model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame

open Critical Filter MeasureTheory
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Length (Band)
open Planar.Recovery.Plane (space vacuum)
open Planar.Recovery.Plane.Hole (Reading)
open UniqueCFT.Entropy
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]

open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Planar.Recovery.Plane.Embedding (realVector)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong
open StatisticalMechanics.PhaseDiagram
open Planar.Recovery.Plane

open Set
open Equator.Contact.Outer (sites)
open Light.Recover (pullback)
open Light.Plane (nested nested_le)
open Magnetic (op op_self)
open Planar.Recovery.Plane.Contact (planePosition)
open Planar.Recovery.Plane.Arm.Diagonal (net generators mem_net)


open StatisticalMechanics
open Arm (Link)

variable {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {β : ℕ → Band}
    {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => realize β v₀ τ
local notation "N" => localNet β v₀ τ
local notation "H" => Hilbert β v₀ τ
local notation "Ω" => origin β v₀ τ

variable {J : space μ →ₗᵢ[ℂ] Hilbert β (nested_le U hW) (ht.mono_left hu)}
    (l : Link ρ β μ π G (nested_le U hW) (ht.mono_left hu) J)
    (hg₀ : Generation t (realize β (nested_le U hW) (ht.mono_left hu))) (hi : Opening.Expands r)

local notation "D₀" => net P N J

open Lower.Frame (Supply side far)

variable (hp : SeparatedProducts t (realize β (nested_le U hW) (ht.mono_left hu)))
    (hx : ∀ X Y : Set ℂ, IsOpen X → IsOpen Y → Bornology.IsBounded X →
      (∀ y ∈ Y, ∃ a b, X ⊆ side a b ∧ y ∈ far a b) →
      ∀ A ∈ localNet β (nested_le U hW) (ht.mono_left hu) X,
      ∀ B ∈ localNet β (nested_le U hW) (ht.mono_left hu) Y,
        let p := J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint
        p * A * p * B * p = p * B * p * A * p)

include r hS hβ he l hg₀ hi hp hx

theorem supply : Supply Ω N D₀ J where
  resets g _ hv _ hI hIc _ _ hX hY bX bY hXc hYc hd :=
    Arm.Product.Physical.resetting r hS hβ hu hW ht he l hg₀ hi hp
      (Guard.corner Current.bounded_twist) (Opening.Buffer.screens (Guard.slit_of_twist Current.bounded_twist))
      (holes_physical r hS hβ hi (g := g) hv hI hIc hX hY bX bY hXc hYc hd)
  exchange := hx

theorem physical : Light.Symmetry.Frames Ω N J D₀ :=
  (supply r hS hβ hu hW ht he l hg₀ hi hp hx).frames (sector r hS hβ hu hW ht he l hg₀ hi)
    fun hr hb hdb hrR hz hY _ hE _ hX hv =>
      annular_split r hS hβ hu hW ht he l hg₀ hi hr hb hdb hrR hz hY hE hX hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame
end
