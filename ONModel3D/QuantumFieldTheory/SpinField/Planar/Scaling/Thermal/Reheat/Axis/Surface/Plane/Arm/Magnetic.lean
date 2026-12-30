module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Magnetic.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Full.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Vacuum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic
import Mathlib.Tactic.Linarith

/-! Two disjoint open squares have simultaneous regular widths.
Use these windows to establish the magnetic algebra on a thermal
realization of the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Magnetic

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

open Lower.Frame (Halo)
open Planar.Recovery.Plane.Arm.Magnetic (pair hole_eq hole_closure square_bounded squares_disjoint)

include r hS hβ hi in
/-- Two distant squares have regular exteriors, separately and together. -/
private theorem windows : ∃ X Y : Set ℂ,
    (IsOpen X ∧ X.Nonempty ∧ Bornology.IsBounded X) ∧ (IsOpen Y ∧ Y.Nonempty ∧ Bornology.IsBounded Y) ∧
      Disjoint (closure X) (closure Y) ∧ Opening.Regular ρ β μ π G a X ∧ Opening.Regular ρ β μ π G a (X ∪ Y) := by
  obtain ⟨s, hs, hsm⟩ := Halo.simultaneous (K := Unit) μ fun _ => pair
  have reg (I : Set Bool) : Opening.Regular ρ β μ π G a (Halo.holes pair I s) :=
    Frame.Halo.exterior r hS hβ hi (hsm ()) I
  have bd (b : Bool) : Bornology.IsBounded ((pair b).hole s) :=
    (square_bounded _ 2).subset (subset_closure.trans (hole_closure b hs))
  have ne (b : Bool) : ((pair b).hole s).Nonempty := by
    refine ⟨if b then 10 else 0, ?_⟩
    rw [hole_eq]
    have h : 0 < 3/2-s/4 := by linarith only [hs.2]
    exact ⟨by rwa [sub_self, abs_zero], by rwa [sub_self, abs_zero]⟩
  have h₁ : Halo.holes pair {false} s = (pair false).hole s := by
    simp only [Halo.holes, mem_singleton_iff, iUnion_iUnion_eq_left]
  have h₂ : Halo.holes pair univ s = (pair false).hole s ∪ (pair true).hole s := by
    ext w
    simp [Halo.holes]
  exact ⟨_, _, ⟨(pair false).hole_open s, ne false, bd false⟩, ⟨(pair true).hole_open s, ne true, bd true⟩,
    squares_disjoint.mono (hole_closure false hs) (hole_closure true hs), h₁ ▸ reg {false}, h₂ ▸ reg univ⟩

include r hS hβ he l hg₀ hi

private theorem compressed {X : Set ℂ} (oX : IsOpen X) (nX : X.Nonempty) (bX : Bornology.IsBounded X)
    (hX : Opening.Regular ρ β μ π G a X) (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)
    (ho : Law.Outside (nested U W) a X f) :
    Light.Recover.pullback P (Law.op (nested U W) f hf) ∈ net P N J := by
  obtain ⟨b, _, hb, hred⟩ := Diagonal.compress r hS hβ hu hW ht he l hg₀ hi oX nX bX hX f hf ho
  rw [hb]
  exact hred.mem

private theorem of_windows {X Y : Set ℂ} (oX : IsOpen X) (nX : X.Nonempty) (bX : Bornology.IsBounded X)
    (oY : IsOpen Y) (nY : Y.Nonempty) (bY : Bornology.IsBounded Y) (hc : Disjoint (closure X) (closure Y))
    (hX : Opening.Regular ρ β μ π G a X) (hZ : Opening.Regular ρ β μ π G a (X ∪ Y))
    (h : ∀ f hf, Law.Outside (nested U W) a X f →
      Light.Recover.pullback P (Law.op (nested U W) f hf) ∈ net P N J) :
    Light.Symmetry.Magnetic Ω N J (net P N J) :=
  have hd : Disjoint X Y := hc.mono subset_closure subset_closure
  of_split r hS hβ hu hW ht he l hg₀ hi hd oX nX bX oY nY bY h
    (Collar.vacuum_mem r hS hβ hu hW ht he hi
      (Guard.corner Current.bounded_twist) (Opening.Buffer.screens (Guard.slit_of_twist Current.bounded_twist))
      oX bX hc hd (Or.inl (bX.union bY)) hX hZ)

/-- On every realizing grid the bounded local magnetic multipliers generate
an algebra equal to its commutant, whose vacuum orbit is the magnetic space. -/
theorem magnetic : Light.Symmetry.Magnetic Ω N J (net P N J) := by
  obtain ⟨X, Y, ⟨oX, nX, bX⟩, ⟨oY, nY, bY⟩, hc, hX, hZ⟩ := windows r hS hβ hi
  exact of_windows r hS hβ hu hW ht he l hg₀ hi oX nX bX oY nY bY hc hX hZ
    (compressed r hS hβ hu hW ht he l hg₀ hi oX nX bX hX)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Magnetic
end
