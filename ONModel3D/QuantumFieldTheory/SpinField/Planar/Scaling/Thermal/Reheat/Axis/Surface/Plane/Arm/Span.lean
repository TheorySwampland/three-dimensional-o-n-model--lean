module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Reach

/-! The cyclic space of the physical diagonal algebra is precisely
the image of the magnetic time-zero record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Diagonal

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

open Planar.Recovery.Plane.Arm.Diagonal (reach orbit_le abelian localize)

include r hS hβ he l hg₀ hi

theorem span : closure (range fun A : D₀ => A.val Ω) = range J := by
  have hj := l.j_vacuum
  refine Subset.antisymm (orbit_le ⟨Planar.Recovery.Plane.vacuum μ,hj⟩) (reach D₀ J ?_)
  intro f hf bf ε hε
  obtain ⟨D,g,b,hD,_,hg,bg,hd,hfit,hs⟩ :=
    Exhaust.approximate r hS hβ hu hi he hf bf hε
  obtain ⟨hm,haction⟩ := lift r hS hβ hu hW ht l hg₀ hD hfit hg bg hs
  refine ⟨g,hg,bg,⟨_,hm⟩,hd,?_⟩
  rw [← hj]
  exact haction (Planar.Recovery.Plane.vacuum μ)

theorem magnetic_of_approximates (h : Scaling.Recovery.Plane.Arm.Cyclic.Approximates D₀) :
    Light.Symmetry.Magnetic Ω N J D₀ :=
  ⟨Scaling.Recovery.Plane.Arm.Cyclic.commutant_eq D₀ abelian h,
    fun _ hX => localize hX,span r hS hβ hu hW ht he l hg₀ hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Diagonal
end
