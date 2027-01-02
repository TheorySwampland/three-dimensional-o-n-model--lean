module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Names
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the measured physical scales of all annuli in the integer ancestor estimate, with no dependence on the added depth below the local mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart

open Finset Filter Critical
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Network.Diagram (radius_triangle radius_distance_comm)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical
open Shield.Cascade
open Shield.Cascade.Placement (mesh shell)
open Shield.Frontier.Letter.Physical
open Shield.Zoom (Cluster)
open Shield.Lattice (Regular point size)
open Experiment (Layout)
attribute [local instance 2000] indexDecidable stopDecidable

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n i₀ : ℕ} {H t : ℝ}
variable [Fintype I] (C : Chart m n H t p d)
variable {L : Layout m} {A : Finset L.Index}
variable {C} (h : C.Present i₀ L)

open Ancestor (names)

def widthBound (m : ℕ) (H : ℝ) := 10 * (H * width m) + 64 * width m

theorem width_large (m : ℕ) (hH : 100 ≤ H) :
    1 ≤ widthBound m H ∧ 10 * (H * width m) ≤ widthBound m H ∧
      64 * (width m:ℝ) ≤ widthBound m H := by
  have h : 1 ≤ (width m : ℝ) := Nat.one_le_cast.mpr (width_pos _)
  unfold widthBound
  have hv : 1 ≤ H * width m := one_le_mul_of_one_le_of_one_le
    (by linarith only [hH]) h
  constructor
  · linarith only [hv,h]
  constructor <;> linarith only [hv,h]

theorem target (hH : 100 ≤ H) (ht : 100 ≤ t) (v : C.Letter) :
    dist (coordinate (spacing m n i₀) L (node h v)) (p v.1.1).x ≤
      widthBound m H * scale (spacing m n i₀) m (L.level (node h v)) ∧
    (p v.1.1).size t (d v.1.1) ≤ widthBound m H * scale (spacing m n i₀) m
      (L.level (node h v)) := by
  have hl : L.level (node h v) = C.level i₀ v.1 + 1 := rfl
  rw [hl,C.active_scale]
  have hd : dist (coordinate (spacing m n i₀) L (node h v)) (p v.1.1).x <
      10 * reach p d t v.1 := by
    rw [dist_eq_norm]
    exact (Collision.norm_le_radius _).trans_lt (center_band h hH ht v).1
  have ht' : 4 ≤ t := by linarith only [ht]
  have hb := mul_le_mul_of_nonneg_right (width_large m hH).2.1 (C.positive (C.depth v.1)).le
  constructor <;> linarith only [hd,hb,C.upper v.1,inner_scale ht' p v.1,reach_pos p ht' v.1]

theorem priced (hm : 0 < m) (H : ℝ) (hH : 100 ≤ H) :
    ∃ K > (0:ℝ), ∀ {I : Type} [Fintype I] {p : I → Spot} {d : I → ℕ} {n : ℕ}
      {t : ℝ} {C : Chart m n H t p d} {i₀ : ℕ} {L : Layout m} (h : C.Present i₀ L),
      100 ≤ t → ((names L 0 (C.apex i₀) (support h)).card : ℝ) ≤
        K * (bill p + Real.log t * (∑ i, d i : ℕ)) := by
  obtain ⟨K,hK,h⟩ := Cost.names_le hm (widthBound m H) (width_large m hH).1
  refine ⟨K,hK,?_⟩
  intro I _ p d n t C i₀ L hp ht
  refine h p d t (by linarith only [ht]) 0 (C.apex i₀) (support hp)
    (scale (spacing m n i₀) m) (scale_pos _ _) (step_size _ _) ?_ ?_
  · rw [C.apex_scale]
    exact C.high.trans (mul_le_mul_of_nonneg_right (width_large m hH).2.2
      (Network.Volume.diameter_nonneg _ _))
  intro x hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  exact ⟨v.1.1,target hp hH ht v⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
