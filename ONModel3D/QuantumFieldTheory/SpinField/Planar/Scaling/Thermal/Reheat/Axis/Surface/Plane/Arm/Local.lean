module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Generation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Remote

/-! A bounded reading supported on a finite plane window reduces
the physical algebra as soon as it acts on the vacuum in the physical
space. Exterior readings commute with the corresponding local net. -/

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

variable {ρ : Measure Ξ} {β : ℕ → Band}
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

open Scaling.Recovery.Plane.Arm.Exhaust (mem_aligned)

section

set_option maxHeartbeats 850000 in
include he l in
theorem remote {Y : Set ℂ} (hY : IsOpen Y) (hb : Bornology.IsBounded Y)
    {b : ℕ → Reading}
    (hstay : ∀ᶠ i in U, ∀ k ∈ (b i).s, planePosition (a i) k.1 ∉ Y) :
    pullback P (op V b) ∈ (N Y).commutant := by
  let F (i : ℕ) := (b i).s.image Prod.fst
  let Q := Rows.patch (sites t alignedPose Y)
  have hQ := Rows.patch_fit v₀ (sites t alignedPose Y)
  have hy : Sweep.Window Y := ⟨hY.measurableSet,hb⟩
  have hloc := l.localized («P» := Q) hY hy hQ
    (.of_forall fun _ => Finset.Subset.refl _)
  apply hloc (Reading.multiplier b)
  have hF := Reading.multiplier_on b F v₀ fun i k hk => Finset.mem_image_of_mem _ hk
  unfold Light.Recover.Remote
  filter_upwards [hF,(Rows.first v₀).eventually hstay] with p hp hstay' hs X
  obtain ⟨hf,Z,hz⟩ := hp
  rw [hz]
  refine Light.Wave.disjoint_commute (Scaling.Equator.Plane.block_disjoint _ ?_) hf hs Z X
  refine Finset.disjoint_left.mpr ?_
  intro u hu hq
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hu
  exact hstay' k hk ((mem_aligned he hy p.1 _).mp hq)

theorem norm_le (b : ℕ → Reading) : ‖pullback P (op V b)‖ ≤ 1 :=
  (Lower.Far.pull_norm P _).trans (Reading.norm_operator_multiplier b V)

include l hg₀

set_option maxHeartbeats 850000 in
theorem restrict {D E : Set ℂ} (hD : Sweep.Window D) (hE : IsOpen E)
    (hb : Bornology.IsBounded E) (hDE : closure D ⊆ E)
    {b : ℕ → Reading} (hfit : ∀ i j, j ∈ (b i).s → j.1 ∈ sites t alignedPose D i)
    {x : H} (hx : op V b (P Ω) = P x) : Reduces P (N E) (op V b) := by
  let B := region V (Rows.patch (sites t alignedPose D)) (Rows.patch_fit v₀ _)
  have hm : op V b ∈ B :=
    ⟨Reading.multiplier b,Reading.multiplier_on b _ v₀ hfit,rfl⟩
  have hlocal : ∀ X ∈ B, pullback P X ∈ N E := by
    intro X hX
    obtain ⟨Y,hy,rfl⟩ := mem_region.mp hX
    exact hg₀.mem hE
      ⟨closure D,hD.bounded.isCompact_closure,hDE,Eventually.of_forall fun p _ hp =>
        subset_closure ((Lower.Surface.fixed_test (t := t) hD p.1 p.2.1 _).mp hp)⟩ hy
  have hc : Dense {y : H | ∃ A ∈ (N E).commutant, y = A Ω} := by
    intro y
    have hc := (l.ambient.cyclic (closure E)ᶜ isClosed_closure.isOpen_compl
      (nonempty_compl.mpr hb.isCompact_closure.ne_univ)).mono
        (l.ambient.localize hE (disjoint_compl_left.mono_right subset_closure))
    refine closure_mono ?_ (hc y)
    rintro _ ⟨A,rfl⟩
    exact ⟨A.val,A.property,rfl⟩
  refine Reduces.of_vacuum hc (op_self V b) ?_ ?_ hx (hlocal _ hm)
  · rw [VonNeumannAlgebra.commutant_commutant]
    exact hlocal _ hm
  · rw [VonNeumannAlgebra.commutant_commutant]
    exact hlocal _ (B.mul_mem hm hm)

set_option maxHeartbeats 850000 in
theorem member {D : Set ℂ} (hD : Sweep.Window D)
    {b : ℕ → Reading} (hfit : ∀ i k, k ∈ (b i).s → k.1 ∈ sites t alignedPose D i)
    (j : space μ →ₗᵢ[ℂ] H) (hj : j (Planar.Recovery.Plane.vacuum μ) = Ω)
    (h : ∀ x, ∃ y, op V b (P (j x)) = P (j y)) :
    pullback P (op V b) ∈ generators P N j := by
  obtain ⟨u,hu'⟩ := h (Planar.Recovery.Plane.vacuum μ)
  rw [hj] at hu'
  let E := Metric.thickening 1 (closure D)
  have ho : IsOpen E := Metric.isOpen_thickening
  have hb : Bornology.IsBounded E := hD.bounded.closure.thickening
  have hd : closure D ⊆ E := Metric.self_subset_thickening zero_lt_one _
  refine ⟨E,ho,hb,b,restrict hu hW ht l hg₀ hD ho hb hd hfit hu',rfl,?_⟩
  intro x
  obtain ⟨y,hy⟩ := h x
  exact ⟨y,pullback_vector hy⟩

end

variable [IsProbabilityMeasure ρ]

set_option maxHeartbeats 850000 in
include r hS hβ l hg₀ in
theorem lift {D : Set ℂ} (hD : Sweep.Window D) {b : ℕ → Reading}
    (hfit : ∀ i k, k ∈ (b i).s → k.1 ∈ sites t alignedPose D i)
    {g : Field 2 → ℝ} (hg : Measurable[zeroRecord] g) (bg : ∀ φ, |g φ| ≤ 1)
    (hs : Square ρ (fun i ξ => (b i).value (π i ξ)) (g ∘ G)) :
    pullback P (op V b) ∈ D₀ ∧
    ∀ x, pullback P (op V b) (J x) = J (Sheet.multiplier μ g hg bg x) := by
  have h := action r hS hβ hu l b g hg bg hs
  refine ⟨mem_net (member hu hW ht l hg₀ hD hfit J
    l.j_vacuum (fun x => ⟨_,h x⟩)),?_⟩
  exact fun x => pullback_vector (h x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Diagonal
end
