module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Record.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Factor.Cover
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith

/-! The magnetic exterior of an annular hole splits between the inner square
and the outside of the frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open UniqueCFT.Entropy
open Scaling.Equator.Contact.Outer (sites)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Recover (pullback)
open Planar.Recovery.Plane (Realization space vacuum)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)
local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "H" => Hilbert hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

include hS ha hl hn he

/-- An exterior event covered by two open regions belongs to every algebra containing
the local magnetic multipliers of both regions. -/
theorem split_mem {Y O₁ O₂ C : Set ℂ} (h₁ : IsOpen O₁) (h₂ : IsOpen O₂) (hC : IsOpen C)
    (hne : C.Nonempty) (hY : (closure Y)ᶜ ⊆ O₁ ∪ O₂) (hO : (O₁ ∪ O₂).Nonempty)
    (hd : Disjoint (O₁ ∪ O₂) C) {B : VonNeumannAlgebra H}
    (hB : ∀ O ∈ ({O₁,O₂} : Set (Set ℂ)), ∀ D : Set ℂ, IsOpen D → Bornology.IsBounded D → D ⊆ O →
      ∀ X ∈ D₀, X ∈ N D → X ∈ B)
    {E : Set (Field 2)} (hE : MeasurableSet[outside μ Y] E) {X : H →L[ℂ] H}
    (hX : X ∈ (N C).commutant) (hv : Marks J E (X Ω)) : X ∈ B := by
  have hrec (O : Set ℂ) (ho : IsOpen O) (hm : O ∈ ({O₁,O₂} : Set (Set ℂ))) (hOC : Disjoint O C) :
      rectangleRecord μ O ≤ MeasurableSpace.generateFrom (cuts (N C) B J) := by
    refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_
    intro F hF
    exact MeasurableSpace.measurableSet_generateFrom
      (patch_cut r hν hS ha hl hn hu hW ht he ho hC hOC (hB O hm) hxy.1 hxy.2.1 hxy.2.2 hF)
  have hle := (footprint_le_rectangle_join μ h₁ h₂ hY hO).trans
    (sup_le (hrec O₁ h₁ (mem_insert _ _) (hd.mono_left subset_union_left))
      (hrec O₂ h₂ (mem_insert_of_mem _ rfl) (hd.mono_left subset_union_right)))
  exact mem_of_events (Planar.Recovery.Plane.Physical.cyclic hν hS ha hl hn hu hW ht he C hC hne)
    (j_vacuum r hν hS ha hl hn hu v₀ ht he) (hle E hE) hX hv

open Lower.Contact (openSquare openSquare_open)
open UniqueCFT.Entropy.PulseWord.Algebra (join le_join_left le_join_right)

omit hS ha hl hn he in
private theorem frame_gap {z : ℂ} {r b : ℝ} (hr : 0 < r)
    (hz : closure (openSquare z b) ⊆ openSquare 0 r) :
    (openSquare 0 r \ closure (openSquare z b)).Nonempty := by
  by_contra hn
  have he : openSquare 0 r = closure (openSquare z b) :=
    Subset.antisymm (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hn)) hz
  have hc : IsClopen (openSquare 0 r) := ⟨he ▸ isClosed_closure,openSquare_open _ _⟩
  rcases isClopen_iff.mp hc with h | h
  · have h0 : (0:ℂ) ∈ openSquare 0 r := by simp [openSquare,hr]
    rw [h] at h0
    exact h0
  · have hm : ((r:ℝ):ℂ) ∈ openSquare 0 r := h ▸ mem_univ _
    have hre : |((r:ℝ):ℂ).re - (0:ℂ).re| < r := hm.1
    rw [Complex.ofReal_re,Complex.zero_re,sub_zero,abs_of_pos hr] at hre
    exact lt_irrefl _ hre

/-- A one-sided magnetic record outside an annulus around a square belongs to the
enlarged square joined with the exterior magnetic record of the frame. -/
theorem annular_split {Y : Set ℂ} {z : ℂ} {s b d R : ℝ} (hs : 0 < s) (hb : 0 < b) (hdb : d ≤ b) (hsR : s ≤ R)
    (hz : closure (openSquare z b) ⊆ openSquare 0 s)
    (hY : closure (openSquare 0 R) \ openSquare z d ⊆ Y)
    {E : Set (Field 2)} (hE : MeasurableSet[outside μ Y] E) {X : H →L[ℂ] H}
    (hX : X ∈ (N Y).commutant) (hv : Marks J E (X Ω)) :
    X ∈ join (N (openSquare z b)) (Light.Symmetry.remote N D₀ s) := by
  have hA := Light.Symmetry.ambient hν hS ha hl hn hu hW ht he
  have hsub : openSquare 0 s ⊆ openSquare 0 R := fun w hw =>
    ⟨hw.1.trans_le hsR,hw.2.trans_le hsR⟩
  have hsub' : openSquare z d ⊆ openSquare z b := fun w hw =>
    ⟨hw.1.trans_le hdb,hw.2.trans_le hdb⟩
  have hCY : openSquare 0 s \ closure (openSquare z b) ⊆ Y := fun w hw =>
    hY ⟨subset_closure (hsub hw.1),fun h => hw.2 (subset_closure (hsub' h))⟩
  refine split_mem r hν hS ha hl hn hu hW ht he (openSquare_open z b)
    (isClosed_closure (s := openSquare 0 s)).isOpen_compl
    ((openSquare_open 0 s).sdiff isClosed_closure) (frame_gap hs hz) ?_ ?_ ?_ ?_ hE
    (UniqueCFT.Entropy.PulseWord.Algebra.anti (hA.generated.mono hCY) hX) hv
  · intro w hw
    by_contra hn'
    rw [mem_union,not_or,mem_compl_iff,not_not] at hn'
    exact hw (subset_closure (hY ⟨closure_mono hsub hn'.2,fun h => hn'.1 (hsub' h)⟩))
  · exact ⟨z,Or.inl (by simp [openSquare,hb])⟩
  · refine disjoint_union_left.mpr ⟨?_,?_⟩
    · exact disjoint_left.mpr fun w hw hw' => hw'.2 (subset_closure hw)
    · exact disjoint_left.mpr fun w hw hw' => hw (subset_closure hw'.1)
  · intro O hO D hD _ hDO X hXD hXN
    rcases hO with rfl | hO
    · exact le_join_left _ _ (hA.generated.mono hDO hXN)
    · rw [mem_singleton_iff] at hO
      refine le_join_right (N (openSquare z b)) _ ⟨hXD,?_⟩
      refine hA.localize (openSquare_open 0 s) ?_ hXN
      exact disjoint_left.mpr fun w hw hw' => (hO ▸ hDO) hw (subset_closure hw')

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
