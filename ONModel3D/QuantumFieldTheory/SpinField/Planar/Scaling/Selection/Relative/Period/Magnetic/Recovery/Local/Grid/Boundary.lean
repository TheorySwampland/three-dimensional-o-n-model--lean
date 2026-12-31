module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An annulus bounds the cell error for both open and half-open
cubes. In dimension three its measure is linear in the mesh size
up to a constant fixed by the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Topology Classical symmDiff

variable {S T : Set (Point 2)} {a v C : ℝ} {x y : Point 2} {i j : Site}

def unit := volume.real (Metric.ball (0 : Point 2) 1)

theorem annulus (x : Point 2) (ha : 0 < a) (hv : a ≤ v) :
    volume (Metric.closedBall x (v+a) \ Metric.ball x (v-a)) ≤
      ENNReal.ofReal ((8*v^2*unit)*a) := by
  have he : Metric.ball x (v-a) ⊆ Metric.closedBall x (v+a) :=
    (Metric.ball_subset_ball (by linarith only [ha])).trans Metric.ball_subset_closedBall
  have hp : 0 ≤ unit := measureReal_nonneg
  have h₀ := ha.trans_le hv
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have ht : volume (Metric.closedBall x (v+a)) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ht (measure_mono sdiff_subset))
    (by positivity),← measureReal_def,measureReal_sdiff he measurableSet_ball ht,
    Measure.addHaar_real_closedBall_eq_addHaar_real_ball]
  have hball (r : ℝ) (hr : 0 ≤ r) : volume.real (Metric.ball x r) = r^3 * unit := by
    rw [measureReal_def,Measure.addHaar_ball _ _ hr,hd,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [hball _ (by positivity),hball _ (sub_nonneg.mpr hv)]
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hv 2) (mul_nonneg hp ha.le)
  linarith only [hh]

theorem enclosed (x : Point 2) (hv : 0 < v) (hs : MeasurableSet S)
    (hi : Metric.ball x v ⊆ S) (ho : S ⊆ Metric.closedBall x v) : Regular S := by
  have hb := Metric.isBounded_closedBall.subset ho
  have hp : 0 ≤ unit := measureReal_nonneg
  refine ⟨hs,hb,8*v^2*unit,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hv] with a ha
  refine le_trans (measure_mono ?_) (annulus x ha.1 ha.2)
  intro y hy
  rw [mem_symmDiff,mem_cover hb ha.1] at hy
  let z := point a (nearest (a⁻¹ • y))
  have hz : dist y z ≤ a := by
    rw [dist_eq_norm]
    exact distance ha.1 (mem_tile.mpr rfl)
  have hu := dist_triangle y z x
  have hw := dist_triangle z y x
  rw [dist_comm z y] at hw
  rw [Set.mem_sdiff,Metric.mem_closedBall,Metric.mem_ball]
  rcases hy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have h₃ : dist z x ≤ v := ho h₁
    have h₄ : v ≤ dist y x := le_of_not_gt (fun h => h₂ (hi h))
    constructor <;> linarith only [h₃,h₄,hz,hu,ha.1]
  have h₃ : v ≤ dist z x := le_of_not_gt (fun h => h₂ (hi h))
  have h₄ : dist y x ≤ v := ho h₁
  constructor <;> linarith only [h₃,h₄,hz,hw,ha.1]

theorem ball (x : Point 2) (hv : 0 < v) : Regular (Metric.ball x v) :=
  enclosed x hv measurableSet_ball Subset.rfl Metric.ball_subset_closedBall

theorem cell (i : Site) : Regular (shiftedCell (embed i)) := by
  refine enclosed (embed i) (by norm_num : (0:ℝ) < 1/2) (measurableSet_shiftedCell _)
    (fun _ hx => in_cell le_rfl hx) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm]
  have h := mem_cell.mp (show x-embed i ∈ Stress.Fixed.Construction.Mesh.Root.cell from hx)
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun j => by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [(h j).1],(h j).2.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid
end
