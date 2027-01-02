module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Radius
import Mathlib.Tactic.Ring

/-! Count cells meeting the translated deletion box. Removing every station of a selected cell also charges the stations outside the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Finset StatisticalMechanics Critical
open scoped Classical

variable {E : Type*} [DecidableEq E] (f : Site → E) (V : Finset Site)
    (v : Site) (K m R : ℕ)

def deleted (V : Finset Site) (v : Site) (K m R : ℕ) : Finset Site :=
  V ∩ StatisticalMechanics.move v (box (Square.erase K (m+R+1)))

theorem deleted_cells :
    ((deleted V v K m R).image f).card ≤ (box (Square.erase K (m+R+1))).card := by
  have h : deleted V v K m R ⊆ StatisticalMechanics.move v (box (Square.erase K (m+R+1))) :=
    inter_subset_right
  exact card_image_le.trans ((card_le_card h).trans_eq (card_map _))

theorem deleted_price :
    (((deleted V v K m R).image f).card : ℝ) ≤ Square.price K m * Energy.volume R :=
  (Nat.cast_le.mpr (deleted_cells f V v K m R)).trans (Square.cells K m R)

theorem same_cell {S : Finset E} (h : (deleted V v K m R).image f ⊆ S) :
    deleted V v K m R ⊆ V.filter (fun i => f i ∈ S) := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_inter.mp hi).1,h (mem_image_of_mem f hi)⟩

theorem survivors {S : Finset E} (h : (deleted V v K m R).image f ⊆ S) :
    V \ V.filter (fun i => f i ∈ S) ⊆ V \ StatisticalMechanics.move v (box (Square.erase K (m+R+1))) := by
  intro i hi
  obtain ⟨hv,hu⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨hv,fun hi => hu (same_cell f V v K m R h (mem_inter.mpr ⟨hv,hi⟩))⟩

theorem station_count (S : Finset E) {A : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hS : (S.card:ℝ) ≤ D * ((deleted V v K m R).image f).card)
    (hf : ∀ y ∈ S, (V.filter fun i => f i = y).card ≤ A) :
    ((V.filter fun i => f i ∈ S).card:ℝ) ≤
      A * D * Square.price K m * Energy.volume R := by
  have hs : V.filter (fun i => f i ∈ S) ⊆
      S.biUnion (fun y => V.filter fun i => f i = y) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨f i,h₂,mem_filter.mpr ⟨h₁,rfl⟩⟩
  have hc := (card_le_card hs).trans (card_biUnion_le_card_mul S _ A hf)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul]
  have hp := hS.trans (mul_le_mul_of_nonneg_left (deleted_price f V v K m R) hD)
  refine (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg A)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
