module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Local

/-! A bounded rectangular germ event has a reducing physical reading
when the enlarged rectangle is available locally and commutes after
compression with the cyclic test algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Magnetic

open MeasureTheory Loop.Time.Light Loop.Time.Light.Recover Filter Set
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Hole (Reading)
open Recovery.Separation.Transfer (Square)
open scoped Topology

open Critical StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Plane (Realization space project)
open Recovery.Strong.Mesh (field)
open Recovery.Plane.Footprint (completed patchGerm)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Loop.Time.Light.Plane.realize hν hv (ht.mono_left hu)
local notation "vac" => Loop.Time.Light.Plane.origin hν hv (ht.mono_left hu)
local notation "mag" => Recovery.Plane.Embedding.j r hν hS ha hl hn hu hv ht he

open UniqueCFT.Entropy
open Equator.Plane (block)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Local (rectangle)
open Redraw (flag)

variable {s : Set (Field 2)} {D : Set ℂ}
    {A M : VonNeumannAlgebra (Loop.Time.Light.Plane.Hilbert hν hv (ht.mono_left hu))}

omit [IsProbabilityMeasure ρ] in
include r he hv in
theorem cylinder (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen D)
    (hs : MeasurableSet[rectangleRecord μ D] s) :
    ∃ b : ℕ → Reading, (∀ i σ, 0 ≤ (b i).value σ) ∧
      Square ρ (fun i x => (b i).value (π i x)) (mark s ∘ g) ∧
      Wave.On V (Rows.patch (sites t alignedPose D)) (Reading.multiplier b) := by
  classical
  let L (φ : Field 2) : Bool := if φ ∈ s then true else false
  have hL (j : Bool) : MeasurableSet[rectangleRecord μ D] (L ⁻¹' {j}) := by
    have ht : L ⁻¹' {true} = s := by ext φ; simp [L]
    have hf : L ⁻¹' {false} = sᶜ := by ext φ; simp [L]
    cases j
    · rw [hf]
      exact hs.compl
    rw [ht]
    exact hs
  have hflag : (fun φ => flag true (L φ)) = mark s := by
    funext φ
    by_cases h : φ ∈ s <;> simp [mark,L,flag,h]
  obtain ⟨F,hF,hSq⟩ := rectangleRecord_label r hi ho hL
  have hF' (i : ℕ) (j : Bool) :
      MeasurableSet[Entry.Reveal.seen ↑(sites t alignedPose D i)] (F i ⁻¹' {j}) := by
    rw [← sampledInformation_aligned he hD i]
    exact hF i j
  let P := sites t alignedPose D
  choose m hm using fun i => Entry.approx (ν := ν.toMeasure) (A := P i) (hF' i)
  obtain ⟨k,hk⟩ := Rows.diagonal_square
    (b := fun j i l σ => flag j (m i l (Entry.observe (block l (P i)) σ)))
    (a := fun j i σ => flag j (F i σ)) (f := fun j x => flag j (L (g x)))
    r.mesh (fun j i => hm i j) hSq
  let b (i : ℕ) : Reading :=
    ⟨block (k i) (P i),fun w => flag true (m i (k i) w),by
      intro w
      unfold flag
      split_ifs <;> norm_num⟩
  refine ⟨b,?_,?_,?_⟩
  · intro i σ
    change 0 ≤ flag true (m i (k i) (Entry.observe _ σ))
    unfold flag
    split_ifs <;> norm_num
  · rw [← hflag]
    exact hk k le_rfl true
  · exact Reading.multiplier_on b P hv fun i _ hi => (Equator.Plane.mem_block.mp hi).1

include r hS ha hl hn he in
set_option maxHeartbeats 850000 in
theorem rectangle_event (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen D)
    (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hm : ∀ X ∈ region V (Rows.patch (sites t alignedPose D))
      (Rows.patch_fit hv _), pullback realize X ∈ M ∧ pullback realize X ∈ A.commutant)
    {u v : ℂ} (hre : u.re ≤ v.re) (him : u.im ≤ v.im) (hsub : rectangle u v ⊆ D)
    (hs : MeasurableSet[patchGerm μ (rectangle u v)] s) :
    Event ρ π g realize A M s := by
  have h₀ := Recovery.Plane.Footprint.patch_le_zeroRecord μ _ _ hs
  obtain ⟨b,hb,hS',hX⟩ := cylinder r hv he hi hD ho (patch_le_rectangleRecord hre him hsub _ hs)
  let B := region V (Rows.patch (sites t alignedPose D)) (Rows.patch_fit hv _)
  have hx : op V b ∈ B := ⟨Reading.multiplier b,hX,rfl⟩
  have hc := hm _ hx
  have hc₂ := (hm _ (B.mul_mem hx hx)).2
  exact ⟨h₀.2,b,hb,hS',Reduces.of_vacuum hcyc (op_self V b) hc.2 hc₂
    (event_vector r hν hS ha hl hn hu hv ht he h₀.2 h₀ hS') hc.1,hc.2⟩

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
