module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Tile
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Moment
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Tactic.Positivity

/-! The expected positive score in the free cube is uniformly bounded.
The sparsity estimate is used only on the record inside the tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Finset MeasureTheory StatisticalMechanics
open Prior.Volume Prior.Sheet
open Plane (sample)
open Window.Ramp.Shell (Origin)

variable {m : ℕ} {J : Finset Site} {Q B : ℝ}

def Coefficient (Q B : ℝ) : Prop :=
  ∀ {m} (t : Tile m) {J}, Sparse J Q → Disjoint J t.part → Local (8*t.width) (t.charge J) B

theorem coefficient (hQ : 0 ≤ Q) : ∃ B : ℝ, 0 < B ∧ Coefficient Q B := by
  obtain ⟨o,_⟩ := Origin.choose NonGaussian.Threshold.free_at_chi zero_lt_one 1 2
  obtain ⟨C,hC,h⟩ := single_gain o Q hQ
  refine ⟨C+1,by positivity,?_⟩
  intro m t J hJ hd
  have hw := t.pos
  have hz (r : ℕ) : move 0 (box r) = box r := by
    ext x
    simpa using (mem_move (Λ := box r) 0 x)
  have hi : box (8*t.width) ⊆ box t.scaled := Critical.Cut.box_subset (by unfold Tile.scaled; omega)
  have hj : t.base J ⊆ box t.scaled := (t.offset_mono inter_subset_right).trans
    (t.offset_small.trans hi)
  have ht : move 0 (box (20*t.width)) ⊆ box t.scaled := by
    rw [hz]
    exact Critical.Cut.box_subset (by unfold Tile.scaled; omega)
  have hu : t.offset t.part ⊆ move 0 (box t.width) := by
    rw [hz]
    exact t.offset_le t.fits
  have hs : Sparse (t.base J) Q := (hJ.restrict inter_subset_left).translate _
  have h₁ : Disjoint (t.offset t.part) (t.base J) :=
    (disjoint_map _).mpr (hd.symm.mono_right inter_subset_left)
  have h₂ : Disjoint (t.offset t.edge) (move 0 (box (2*t.width))) := by
    rw [hz]
    exact t.offset_edge
  have ht' := (t.offset_mono t.edge_small).trans (t.offset_small.trans hi)
  have hb := (h hw ht hj (hs.restrict inter_subset_left).thin hu h₁ ht' h₂).event
    Set.univ MeasurableSet.univ
  rw [setIntegral_univ,probReal_univ,Real.one_rpow,mul_one] at hb
  exact ⟨by omega,continuous_gain.max continuous_const,fun _ => le_max_right _ _,
    t.charge_local J,hb.trans (le_add_of_nonneg_right zero_le_one)⟩

def Tile.cell (t : Tile m) (hb : Coefficient Q B) (hJ : Sparse J Q)
    (hd : Disjoint J t.part) : Cell m B :=
  ⟨t.centre,8*t.width,t.charge J,hb t hJ hd,t.inside⟩

theorem Tile.cell_region (t : Tile m) (hb : Coefficient Q B) (hJ : Sparse J Q)
    (hd : Disjoint J t.part) : (t.cell hb hJ hd).region = t.big := rfl

theorem Tile.cell_le (t : Tile m) (hb : Coefficient Q B) (hJ : Sparse J Q)
    (hd : Disjoint J t.part) (x : Config) :
    t.score J (shift t.centre x) ≤ (t.cell hb hJ hd).read x := le_max_left _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
