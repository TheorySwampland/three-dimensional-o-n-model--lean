module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fundamental phase domain is centred at the origin.
Translate the floor argument by a half cell before using
the lattice partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Phase

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Construction.Mesh
open Construction.Response.Cell (cube compact_cube cube_mass)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (siteAt site_measurable)

variable {z : Site} {x : Point 2} {L : ℝ}

def index (F : Frame) (x : Point 2) : Site :=
  siteAt F (x+(fun _ => exp (-F.t)/2 : Point 2))

def square (F : Frame) (z : Site) := index F ⁻¹' {z}

def offset (F : Frame) (x : Point 2) := exp (-F.t) • x

theorem square_measurable (F : Frame) (z : Site) : MeasurableSet (square F z) :=
  (measurableSet_singleton z).preimage
    ((site_measurable F).comp (measurable_id.add measurable_const))

theorem cube_eq : Root.cell =ᵐ[volume] cube := by
  have hm : volume cube = 1 := by
    rw [cube,closedBall_pi _ (by norm_num : (0:ℝ) ≤ 1/2),volume_pi_pi]
    norm_num [Real.closedBall_eq_Icc,Real.volume_Icc]
  refine ae_eq_of_subset_of_measure_ge ?_ (by rw [hm,Root.volume_cell])
    Root.measurableSet_cell.nullMeasurableSet compact_cube.measure_lt_top.ne
  intro y hy
  rw [cube,Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg
    (by norm_num : (0:ℝ) ≤ 1/2)]
  intro i
  obtain ⟨h₁,h₂⟩ := Root.mem_cell.mp hy i
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith only [h₁],h₂.le⟩

theorem in_square (F : Frame) (z : Site) (x : Point 2) :
    offset F x + F.position z ∈ square F z ↔ x ∈ Root.cell := by
  change index F _ = z ↔ _
  rw [Root.mem_cell,funext_iff,F.position_eq]
  refine forall_congr' fun i => ?_
  change ⌊(exp (-F.t)*x i + exp (-F.t)*(z i:ℝ) + exp (-F.t)/2) / exp (-F.t)⌋ = z i ↔ _
  rw [show (exp (-F.t)*x i + exp (-F.t)*(z i:ℝ) + exp (-F.t)/2) / exp (-F.t) =
    x i + (z i:ℝ) + 1/2 by field_simp,Int.floor_eq_iff]
  constructor <;> intro h <;> constructor <;> linarith only [h]

end Phase

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
