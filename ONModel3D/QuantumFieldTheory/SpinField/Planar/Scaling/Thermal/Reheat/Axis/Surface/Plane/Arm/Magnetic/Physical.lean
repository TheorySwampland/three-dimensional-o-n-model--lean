module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic.Words
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic.Maximal

/-! A split thermal vacuum yields totality for the commuting words
of the two sides. With the exterior compressions this makes the
diagonal algebra maximal abelian on the whole physical space. -/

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


open Equator.Contact.Outer
open Planar.Recovery.Plane.Arm (side)
open Planar.Recovery.Plane.Arm.Magnetic (words words_star words_pull maximal)
open Intersection (closed applied ops swap)

section

variable {β : ℕ → Band} {V : Ultrafilter Light.Index} {a : ℕ → Spacing}
    {X Y : Set ℂ} {S : Set (ℕ → Reading)}

theorem words_total {hd : Disjoint X Y} {A B : Set (ℕ → Reading)} (hA : A ⊆ S) (hB : B ⊆ S) :
    Intersection.bounded β V a X Y hd A B ≤ (Submodule.span ℂ {y | ∃ g ∈ words V a X Y S,
      g (Light.Ultra.vector V (Law.root β a X Y hd)) = y}).topologicalClosure := by
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨_, ⟨c, hc, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, _, ⟨f, hf, ho, rfl⟩, rfl⟩, rfl⟩
  refine ⟨_, ⟨f, hf, ho, _, mul_mem (Submonoid.subset_closure ⟨c, hB hc, rfl⟩)
    (Submonoid.subset_closure ⟨b, hA hb, rfl⟩), rfl⟩, ?_⟩
  change Law.op V f hf (Multiply.Magnetic.op V c (Multiply.Magnetic.op V b _)) = _
  have h₁ : Commute (Law.op V f hf) (Multiply.Magnetic.op V c) := Law.op_read V f hf c
  have h₂ : Commute (Law.op V f hf) (Multiply.Magnetic.op V b) := Law.op_read V f hf b
  rw [swap h₁, swap h₂]

end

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

set_option maxHeartbeats 1200000 in
include r hS hβ he l hg₀ hi in
theorem of_split {X Y : Set ℂ} (hd : Disjoint X Y)
    (hX : IsOpen X) (nX : X.Nonempty) (bX : Bornology.IsBounded X)
    (hY : IsOpen Y) (nY : Y.Nonempty) (bY : Bornology.IsBounded Y)
    (hZ : ∀ f hf, Law.Outside V a X f → pullback P (Law.op V f hf) ∈ D₀)
    (hvac : Light.Ultra.vector V (state β) ∈
      closed (applied (ops V (side ρ π G a U Y)) (applied (ops V (side ρ π G a U X))
        {Light.Ultra.vector V (Law.root β a X Y hd)}))) :
    Light.Symmetry.Magnetic Ω N J D₀ := by
  have cy {D : Set ℂ} (hD : IsOpen D) (nD : D.Nonempty) := l.ambient.cyclic D hD nD
  let T := side ρ π G a U Y ∪ side ρ π G a U X
  have hred : ∀ b ∈ T, Scaling.Equator.Contact.Outer.Multiply.Reduces P D₀
      (Scaling.Equator.Contact.Outer.Multiply.Magnetic.op V b) := by
    rintro b (⟨hb, f, hf, hf', h⟩ | ⟨hb, f, hf, hf', h⟩)
    · exact Diagonal.exterior r hS hβ hu hW ht he l hg₀ hi hY nY hb hf hf' h
    · exact Diagonal.exterior r hS hβ hu hW ht he l hg₀ hi hX nX hb hf hf' h
  refine ⟨maximal P D₀ Planar.Recovery.Plane.Arm.Diagonal.abelian (words V a X Y T) (fun _ => words_star) (fun _ => words_pull P D₀ hred
    (fun f hf ho => hZ f hf ?_)) (Light.Ultra.vector V (Law.root β a X Y hd)) fun x => ?_,
    fun _ h => Planar.Recovery.Plane.Arm.Diagonal.localize h, Diagonal.span r hS hβ hu hW ht he l hg₀ hi⟩
  · exact ho.mono fun p hp x y h => hp x y (Hole.Assembly.agree.mpr fun i hi =>
      Hole.Assembly.agree.mp h i fun h' => hi (by rw [Law.bits_union]; exact Finset.mem_union_left _ h'))
  · exact words_total subset_union_left subset_union_right
      (Intersection.physical β hW τ he l.localized hd hX bX hY bY (cy hX nX) (cy hY nY) hvac x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Magnetic
end
