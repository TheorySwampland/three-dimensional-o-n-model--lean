module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Estimate
import Mathlib.Tactic.Positivity

/-! Translate the half-open cells by the common origin. Exact disjointness keeps every face in one cell and gives the discrete sum its physical volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open scoped Topology Classical symmDiff

variable {S : Finset Site} {a v R r δ : ℝ} {x y z : Point 2} {i j : Site}

open Letter.Period.Magnetic.Recovery.Local.Grid (tile_measurable tile_mass)

def piece (a : ℝ) (z : Point 2) (i : Site) := (fun y => y - z) ⁻¹' tile a i

def tiles (a : ℝ) (z : Point 2) (S : Finset Site) := ⋃ i ∈ S, piece a z i

def address (a : ℝ) (z x : Point 2) := nearest (a⁻¹ • (x-z))

theorem mem_piece : x ∈ piece a z i ↔ address a z x = i := mem_tile

theorem mem_tiles : x ∈ tiles a z S ↔ address a z x ∈ S := by
  simp [tiles,mem_piece]

theorem measurable_piece (a : ℝ) (z : Point 2) (i : Site) :
    MeasurableSet (piece a z i) :=
  (measurable_id'.sub measurable_const) (tile_measurable a i)

theorem measurable_tiles (a : ℝ) (z : Point 2) (S : Finset Site) :
    MeasurableSet (tiles a z S) :=
  MeasurableSet.biUnion S.countable_toSet fun i _ => measurable_piece a z i

theorem separate (a : ℝ) (z : Point 2) : Pairwise fun i j => Disjoint (piece a z i) (piece a z j) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ h₁ h₂ =>
    h ((mem_piece.mp h₁).symm.trans (mem_piece.mp h₂))

theorem mass (ha : 0 < a) (z : Point 2) (i : Site) :
    MeasureTheory.volume (piece a z i) = ENNReal.ofReal (a^3) :=
  ((measurePreserving_sub_right MeasureTheory.volume z).measure_preimage
    (tile_measurable a i).nullMeasurableSet).trans (tile_mass ha i)

variable {E : Type} [NormedAddCommGroup E]

theorem integrable (ha : 0 < a) (z : Point 2) (S : Finset Site) (f : Site → E) :
    IntegrableOn (fun x => f (address a z x)) (tiles a z S) := by
  refine integrableOn_finset_iUnion.mpr fun i _ =>
    (integrableOn_const (C := f i) ?_).congr_fun
      (fun _ h => congrArg f (mem_piece.mp h).symm) (measurable_piece _ _ _)
  rw [mass ha]
  exact ENNReal.ofReal_ne_top

theorem integral [NormedSpace ℝ E] [CompleteSpace E]
    (ha : 0 < a) (z : Point 2) (S : Finset Site) (f : Site → E) :
    (∫ x in tiles a z S, f (address a z x)) = ∑ i ∈ S, (a^3) • f i := by
  rw [tiles,integral_biUnion_finset _ (fun i _ => measurable_piece _ _ i)
    (fun _ _ _ _ h => separate a z h)
    (fun i hi => (integrable ha z S f).mono_set (fun x hx => mem_iUnion₂.mpr ⟨i,hi,hx⟩))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_fun (measurable_piece a z i)
    (show EqOn (fun x => f (address a z x)) (fun _ => f i) (piece a z i) from
      fun _ hx => congrArg f (mem_piece.mp hx)),setIntegral_const,measureReal_def,
      mass ha,ENNReal.toReal_ofReal (by positivity)]

theorem sum [NormedSpace ℝ E] [CompleteSpace E]
    (ha : 0 < a) (z : Point 2) (S : Finset Site) (f : Site → E) :
    (∑ i ∈ S, f i) = ∫ x in tiles a z S, (a^3)⁻¹ • f (address a z x) := by
  refine Eq.trans ?_ (integral ha z S (fun i => (a^3)⁻¹ • f i)).symm
  exact Finset.sum_congr rfl fun i _ => (smul_inv_smul₀ (pow_pos ha 3).ne' (f i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end
