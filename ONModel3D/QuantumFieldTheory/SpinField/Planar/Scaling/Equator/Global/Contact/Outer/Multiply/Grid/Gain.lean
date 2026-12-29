module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Jump
import Mathlib.Tactic.Linarith

/-! Sandwich a digit forecast between the original annulus and
the actual added seam. Squared projection increments telescope,
so no dimension factor enters the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid

open Filter MeasureTheory UniqueCFT.Entropy
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open Equator.Plane (block place)
open Equator.Plane.Bridge (Config)
open Equator.Plane.Bridge.Bits (table)
open Entry.Reveal (seen seen_le seen_mono)
open Recovery.Plane.Transport (record)
open Recovery.Plane.Contact (ordered_dist)
open Recovery.Cell (information)
open Scaling.Selection.Letter.Packet.Field.Plane.Projection (represents)

private theorem gain {Ω : Type*} {I J : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {f : Ω → ℝ} (hf : MemLp f 2 ν.toMeasure)
    (hi : I ≤ m) (hj : J ≤ m) (h : I ≤ J) :
    (∫ σ, (ν.toMeasure[f | J] σ - ν.toMeasure[f | I] σ)^2 ∂ν.toMeasure) =
      ‖(record ν.toMeasure hj).starProjection (hf.toLp f)‖^2 -
      ‖(record ν.toMeasure hi).starProjection (hf.toLp f)‖^2 := by
  have h₁ := (represents hi (hf.toLp f)).trans (condExp_congr_ae hf.coeFn_toLp)
  have h₂ := (represents hj (hf.toLp f)).trans (condExp_congr_ae hf.coeFn_toLp)
  rw [← Scalar.dist_sq h₂ h₁,dist_comm]
  exact ordered_dist (A := record ν.toMeasure hi) (B := record ν.toMeasure hj)
    (lpMeas_mono ν.toMeasure h) _

theorem gain_le {Ω : Type*} {L M J T : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {f : Ω → ℝ} (hf : MemLp f 2 ν.toMeasure)
    (ht : T ≤ m)
    (hlm : L ≤ M) (hmt : M ≤ T) (hlj : L ≤ J) (hjt : J ≤ T)
    {ε δ : ℝ} (hu : (∫ σ, (ν.toMeasure[f | J] σ - ν.toMeasure[f | L] σ)^2 ∂ν.toMeasure) ≤ ε)
    (hv : (∫ σ, (ν.toMeasure[f | T] σ - ν.toMeasure[f | J] σ)^2 ∂ν.toMeasure) ≤ δ) :
    (∫ σ, (ν.toMeasure[f | M] σ - ν.toMeasure[f | L] σ)^2 ∂ν.toMeasure) ≤ ε+δ := by
  have hm := hmt.trans ht
  have hj := hjt.trans ht
  have hl := hlm.trans hm
  have h₀ : 0 ≤ (∫ σ, (ν.toMeasure[f | T] σ - ν.toMeasure[f | M] σ)^2 ∂ν.toMeasure) :=
    integral_nonneg fun _ => sq_nonneg _
  rw [gain hf hm ht hmt] at h₀
  rw [gain hf hl hj hlj] at hu
  rw [gain hf hj ht hjt] at hv
  rw [gain hf hl hm hlm]
  linarith only [h₀,hu,hv]

def raised (s : Finset Sweep.Site) : Finset Site := s.image place

theorem raised_information (s : Finset Sweep.Site) : information (raised s) = seen ↑s := by
  rw [Entry.seen_eq_information,raised,Finset.coe_image]

theorem raised_union (s t : Finset Sweep.Site) : information (↑(raised s) ∪ ↑(raised t)) =
    seen ↑(s ∪ t) := by
  rw [Entry.seen_eq_information,raised,raised,Finset.coe_image,Finset.coe_image,
    Finset.coe_union,Set.image_union]

theorem gain_between {ν : ProbabilityMeasure Config} {f : Config → ℝ}
    (hf : MemLp f 2 ν.toMeasure) {A B D B' D' : Finset Sweep.Site} {k : ℕ}
    (ha : A ⊆ B) (hb : B' ⊆ B) (hd : D ⊆ D') {ε δ : ℝ}
    (hu : (∫ σ, (ν.toMeasure[f | seen ↑(D' \ B')] σ -
      ν.toMeasure[f | table (block k (D \ B))] σ)^2 ∂ν.toMeasure) ≤ ε)
    (hv : (∫ σ, (ν.toMeasure[f | information (↑(raised (D' \ B')) ∪ ↑(raised (B' \ A)))] σ -
      ν.toMeasure[f | information ↑(raised (D' \ B'))] σ)^2 ∂ν.toMeasure) ≤ δ) :
    (∫ σ, (ν.toMeasure[f | table (block k (D \ A))] σ -
      ν.toMeasure[f | table (block k (D \ B))] σ)^2 ∂ν.toMeasure) ≤ ε+δ := by
  rw [raised_union,raised_information] at hv
  have h₁ : D \ B ⊆ D \ A :=
    fun _ hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      fun he => (Finset.mem_sdiff.mp hx).2 (ha he)⟩
  have h₂ : D \ B ⊆ D' \ B' :=
    fun _ hx => Finset.mem_sdiff.mpr ⟨hd (Finset.mem_sdiff.mp hx).1,
      fun he => (Finset.mem_sdiff.mp hx).2 (hb he)⟩
  have h₃ : D \ A ⊆ (D' \ B') ∪ (B' \ A) := by
    intro x hx
    obtain ⟨hx',hx''⟩ := Finset.mem_sdiff.mp hx
    by_cases h : x ∈ B'
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,hx''⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd hx',h⟩)
  exact gain_le hf (seen_le _) (Equator.Plane.Bridge.Bits.mono (Equator.Plane.block_mono le_rfl h₁))
    ((Entry.table_le_seen _ _).trans (seen_mono (Finset.coe_subset.mpr h₃)))
    ((Entry.table_le_seen _ _).trans (seen_mono (Finset.coe_subset.mpr h₂)))
    (seen_mono (Finset.coe_subset.mpr Finset.subset_union_left)) hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid
end
