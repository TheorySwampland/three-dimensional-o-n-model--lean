module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The small half-open cells form an exact partition, even on
their faces. Positive a denotes the reciprocal mesh size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Topology Classical symmDiff

variable {S T : Set (Point 2)} {a v C : ℝ} {x y : Point 2} {i j : Site}

def point (a : ℝ) (i : Site) := a • embed i

def tile (a : ℝ) (i : Site) := (fun x : Point 2 => a⁻¹ • x) ⁻¹' shiftedCell (embed i)

theorem mem_tile : x ∈ tile a i ↔ nearest (a⁻¹ • x) = i := cell_iff

theorem tile_measurable (a : ℝ) (i : Site) : MeasurableSet (tile a i) :=
  (measurable_id'.const_smul a⁻¹) (measurableSet_shiftedCell (embed i))

theorem tiles (a : ℝ) : Pairwise fun i j => Disjoint (tile a i) (tile a j) := by
  intro i j hij
  exact disjoint_left.mpr fun _ hi hj => hij ((mem_tile.mp hi).symm.trans (mem_tile.mp hj))

theorem tile_mass (ha : 0 < a) (i : Site) : volume (tile a i) = ENNReal.ofReal (a^3) := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have ht : volume (shiftedCell (embed i)) = 1 :=
    ((measurePreserving_sub_right volume (embed i)).measure_preimage
      measurableSet_cell.nullMeasurableSet).trans volume_cell
  rw [tile,Measure.addHaar_preimage_smul volume (inv_ne_zero ha.ne'),hd,ht,mul_one,inv_pow,
    inv_inv,abs_of_pos (by positivity)]

theorem tile_real (ha : 0 < a) (i : Site) : volume.real (tile a i) = a^3 := by
  rw [measureReal_def,tile_mass ha,ENNReal.toReal_ofReal (by positivity)]

theorem distance (ha : 0 < a) (hx : x ∈ tile a i) : ‖x-point a i‖ ≤ a := by
  have hb : a⁻¹ • x - embed i ∈ cell := hx
  have hc := norm_offset_le (a⁻¹ • x - embed i)
  rw [offset,indicator_of_mem hb,id_eq] at hc
  have he := mul_le_mul_of_nonneg_left hc ha.le
  rwa [← norm_smul_of_nonneg ha.le,smul_sub,smul_inv_smul₀ ha.ne',mul_one] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid
end
