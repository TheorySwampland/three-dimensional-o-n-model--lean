module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Distance
import Mathlib.Tactic.Linarith

/-! Every active visit lies well inside its own annulus. This margin separates visits from different annuli by more than the sum of their exclusion radii. -/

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
open Network.Diagram (radius_triangle radius_distance_comm)
variable {i j : Position d} {x y : Point 2}

def Active (p : I → Spot) (d : I → ℕ) (t : ℝ) (i : Position d) (x : Point 2) :=
  reach p d t i ≤ dist (p i.1).x x ∧ dist (p i.1).x x ≤ 5 * reach p d t i

theorem Active.shell (hx : Active p d t i x) :
    x ∈ shellOf p d t i := by
  constructor <;> linarith only [hx.1,hx.2]

theorem Active.near (hx : Active p d t i x) (ht : 4 ≤ t)
    (hy : dist x y ≤ reach p d t i / 2) : y ∈ shellOf p d t i := by
  constructor <;>
    linarith only [hx.1,hx.2,reach_pos p ht i,hy,dist_triangle (p i.1).x x y,
      dist_triangle_right (p i.1).x x y]

private theorem Active.ordered (hp : Wide p) (ht : 100 ≤ t)
    (hx : Active p d t i x) (hy : Active p d t j y) (hh : i ≠ j)
    (he : j.2.val ≤ i.2.val) :
    (reach p d t i + reach p d t j)/2 < dist x y := by
  have h₀ : 4 ≤ t := by linarith
  by_cases h : i.1 = j.1
  · have ha : (p i.1).x = (p j.1).x := congrArg (fun z => (p z).x) h
    have hi := hx.2
    rw [ha] at hi
    linarith only [hi,hy.1,subsequent (p := p) ht h hh he,reach_pos p h₀ i,
      dist_triangle (p j.1).x x y]
  linarith only [different hp ht h,hx.2,hy.2,reach_pos p h₀ i,reach_pos p h₀ j,
    dist_triangle (p i.1).x x y,dist_triangle_right (p i.1).x (p j.1).x y]

theorem Active.apart (hp : Wide p) (ht : 100 ≤ t)
    (hx : Active p d t i x) (hy : Active p d t j y) (hh : i ≠ j) :
    (reach p d t i + reach p d t j)/2 < dist x y := by
  rcases le_total j.2.val i.2.val with h|h
  · exact Active.ordered hp ht hx hy hh h
  rw [add_comm,dist_comm]
  exact Active.ordered hp ht hy hx hh.symm h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
