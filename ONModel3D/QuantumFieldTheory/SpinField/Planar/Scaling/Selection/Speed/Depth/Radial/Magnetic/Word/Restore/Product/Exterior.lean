module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Clear
import Mathlib.Tactic.Linarith

/-! The portion retained for earlier annuli starts outside the full exploration region. The sensor at the fine mesh and every coarse shell cell stay inside their assigned annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (axis)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Volume (diameter size_le)
open scoped Classical Topology

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n : ℕ} {H t : ℝ}

open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (MeshScale)
open Shield.Cascade.Placement (rate)
open Experiment (Layout)
open Real (log)

variable {k i₀ R : ℕ} {L : Layout m} {C : ℝ}

open MeasureTheory StatisticalMechanics
open Shield.Lattice (Menu decay coefficient ranks span)
open Shield.Raw.Gate (low_cost)
open Chain.Scale.Report.Gain.Joining.Projection (costAt)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {N : ℕ} {η χ c₀ θ : ℝ}

open Shield.Lattice (Scene Query axis MeshScale)
open Shield.Layer (Sensor Issue)
open Shield.Layer.Issue (source)

variable [Fintype I] {ℓ : ℕ} {b : Site} {σ : Sensor L}
    {g : Menu ν m N η χ c₀} {i : Position d} {c : Chart m n H t p d}

namespace Chart

open Chain.Scale.Report.Gain
open Shield.Lattice (centerAt)
open Shield.Raw.Gate (Under)
variable {x : Site} {T : Finset Site}

open Shield.Cascade.Placement (shell)
open Shield.Lattice (Space)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)

variable {j : Position d} {y : Space}

def exterior (p : I → Spot) (d : I → ℕ) (t : ℝ) (i : Position d) :=
  {x | 6*reach p d t i < dist (p i.1).x x}

theorem clear (h : Scheme g H t θ) (c : Chart m n H t p d) (i : Position d) (k i₀ : ℕ) :
    (ruler m n k i₀).Clear (rawLevel k i₀ (c.depth i)) (4*c.u i) g.R (axis 1 (c.z i))
      (exterior p d t i) := by
  intro y hy
  rw [c.at_raw_level,MeshScale.axis_eq,mul_one] at hy
  have he := c.inside_window h.wide h.sensor_bound h.large i hy
  change ¬ 6*reach p d t i < dist (p i.1).x y
  exact not_lt.mpr (by
    linarith only [he,reach_pos (t := t) p (by linarith only [h.large]) i])

theorem near_letter (h : Scheme g H t θ) (c : Chart m n H t p d)
    (hx : x ∈ shell (c.u i) (c.z i)) :
    dist (axis (c.a (c.depth i)) (c.z i)) (axis (c.a (c.depth i)) x) ≤
      (4*c.u i:ℕ)*c.a (c.depth i) ∧
    Active p d t i (axis (c.a (c.depth i)) x) := by
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hx
  have h₁ : dist x (c.z i) ≤ (4*c.u i:ℕ) := mem_move_box.mp hu
  have h₂ : (2*c.u i:ℕ) < dist x (c.z i) := lt_of_not_ge fun hh => hl (mem_move_box.mpr hh)
  rw [dist_comm] at h₁ h₂
  rw [Shield.Lattice.axis_dist (c.positive _),mul_comm ((4*c.u i:ℕ):ℝ)]
  refine ⟨mul_le_mul_of_nonneg_left h₁ (c.positive _).le,
    c.from_window h.wide h.sensor_bound h.large i ?_ ?_⟩
  · rw [Shield.Lattice.axis_dist (c.positive _)]
    exact mul_le_mul_of_nonneg_left (h₁.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))) (c.positive _).le
  rw [Shield.Lattice.axis_dist (c.positive _)]
  exact mul_le_mul_of_nonneg_left h₂.le (c.positive _).le

theorem fine_cell (h : Scheme g H t θ) (c : Chart m n H t p d)
    (hx : Division.center n x ∈ annuli p t d i)
    (hy : dist (Division.center n x) y ≤ c.a 0 / 2) :
    y ∈ shellOf p d t i := by
  have h₀ := (Cost.increasing c.positive (Cost.ratio g.positive c.positive c.step))
    (Nat.zero_le (c.depth i))
  have ht : 4 ≤ t := by linarith only [h.large]
  obtain ⟨h₁,h₂⟩ := fine_support i hx
  constructor <;>
    linarith only [h₀,hy,h₁,h₂,c.ample h.wide i,reach_pos p ht i,
      dist_triangle (p i.1).x (Division.center n x) y,
      dist_triangle_right (p i.1).x (Division.center n x) y]

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
