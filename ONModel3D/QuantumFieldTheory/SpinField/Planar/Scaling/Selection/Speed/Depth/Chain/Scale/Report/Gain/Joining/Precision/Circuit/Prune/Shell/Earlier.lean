module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Shell.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Read larger radii first. Every earlier annular test and every earlier sensor is outside the next query ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter Critical
open QFTInfra.Foundation (Point)
open Network.Diagram (radius_triangle radius_distance_comm)
open Chain.Scale.Report.Gain.Joining
open Precision.Circuit.Prune
open scoped Classical

variable {I : Type} {p : I → Spot} {d : I → ℕ} {t : ℝ} {i j : Position d}
    {x y : Point 2}
local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

namespace Buffered

theorem alternatives (hp : Buffered p d t) (ht : 100 ≤ t) (hh : i ≠ j)
    (he : reach p d t i ≤ reach p d t j) :
    (dist (p i.1).x (p j.1).x ≤ reach p d t j/10^4 ∧
      reach p d t i ≤ reach p d t j/10^4) ∨
    100*(reach p d t i+reach p d t j) ≤ dist (p i.1).x (p j.1).x := by
  have ht₁ : 1 ≤ t := by linarith only [ht]
  have hu : 4 ≤ t := by linarith only [ht]
  have hi := reach_pos p hu i
  have hj := reach_pos p hu j
  have hx := Nest.Ring.extent_large ht₁ (bandRing p d ht i)
  have hy := Nest.Ring.extent_large ht₁ (bandRing p d ht j)
  let a := bandRing p d ht
  have h₁ : dist (p i.1).x (p j.1).x ≤ ρ ((a i).pos-(a j).pos) := by
    rw [dist_eq_norm]
    exact Collision.norm_le_radius _
  have h₂ : ρ ((a i).pos-(a j).pos) ≤ 2 * dist (p i.1).x (p j.1).x := by
    rw [dist_eq_norm]
    exact Collision.Ring.radius_le_two_norm _
  have hh' : Disjoint ((a i).shell t) ((a j).shell t) :=
    hp ht (Set.mem_univ _) (Set.mem_univ _) hh
  change 10^6 * (10*reach p d t i) ≤ (a i).extent t at hx
  change 10^6 * (10*reach p d t j) ≤ (a j).extent t at hy
  rcases Nest.Ring.alternatives ht₁ hh' with h|h|h
  · left
    change ρ ((a i).pos-(a j).pos) + (a i).extent t ≤ 10*reach p d t j/10^7 at h
    constructor <;> linarith only [h,h₁,hx,hi,hj,dist_nonneg (x := (p i.1).x) (y := (p j.1).x)]
  · have hv : 2*(10*reach p d t j) < 10*reach p d t i := h.size ht₁
    linarith only [he,hv,hj]
  · rw [Nest.Ring.Apart] at h
    right
    linarith only [h,h₂,hx,hy,hi,hj]

theorem previous (hp : Buffered p d t) (ht : 100 ≤ t) (hh : i ≠ j)
    (he : reach p d t i ≤ reach p d t j) (hx : x ∈ shellOf p d t j) :
    6 * reach p d t i < dist (p i.1).x x := by
  have hj := reach_pos p (by linarith only [ht] : 4 ≤ t) j
  have hi := reach_pos p (by linarith only [ht] : 4 ≤ t) i
  rcases hp.alternatives ht hh he with h|h
  · have hv := dist_triangle (p j.1).x (p i.1).x x
    rw [dist_comm (p j.1).x (p i.1).x] at hv
    linarith only [h.1,h.2,hx.1,hv,hj]
  linarith only [h,hx.2,hi,hj,dist_triangle_right (p i.1).x (p j.1).x x]

theorem ordered (hp : Buffered p d t) (ht : 100 ≤ t) (hh : i ≠ j)
    (he : reach p d t i ≤ reach p d t j)
    (hx : Active p d t i x) (hy : Active p d t j y) :
    (reach p d t i + reach p d t j)/2 < dist x y := by
  have hj := reach_pos p (by linarith only [ht] : 4 ≤ t) j
  have hi := reach_pos p (by linarith only [ht] : 4 ≤ t) i
  rcases hp.alternatives ht hh he with h|h
  · have hv := dist_triangle (p j.1).x (p i.1).x y
    rw [dist_comm (p j.1).x (p i.1).x] at hv
    linarith only [h.1,h.2,hx.2,hy.1,hv,hj,dist_triangle (p i.1).x x y]
  linarith only [h,hx.2,hy.2,hi,hj,
    dist_triangle (p i.1).x x y,dist_triangle_right (p i.1).x (p j.1).x y]

theorem gaps (hp : Buffered p d t) (ht : 100 ≤ t) :
    Shield.Lattice.MeshScale.Gaps (fun i : Position d => (p i.1).x) (reach p d t) := by
  intro i j hij x y hx hx' hy hy'
  rcases le_total (reach p d t i) (reach p d t j) with he|he
  · exact hp.ordered ht hij he ⟨hx,hx'⟩ ⟨hy,hy'⟩
  rw [add_comm,dist_comm]
  exact hp.ordered ht hij.symm he ⟨hy,hy'⟩ ⟨hx,hx'⟩

end Buffered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
