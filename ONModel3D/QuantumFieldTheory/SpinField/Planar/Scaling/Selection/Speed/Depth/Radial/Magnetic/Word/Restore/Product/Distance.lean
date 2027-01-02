module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Bounds
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! Reading from the outside inward leaves a complete gap between successive annuli. On different legs the gap follows from the given separation of insertion points. -/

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

theorem different (hp : Wide p) (ht : 100 ≤ t) (h : i.1 ≠ j.1) :
    100 * (reach p d t i + reach p d t j) ≤ dist (p i.1).x (p j.1).x := by
  have h₀ : 4 ≤ t := by linarith
  have hi := (mul_le_mul_of_nonneg_right ht (reach_pos p h₀ i).le).trans (reach_le p h₀ i)
  have hj := (mul_le_mul_of_nonneg_right ht (reach_pos p h₀ j).le).trans (reach_le p h₀ j)
  rw [dist_eq_norm]
  linarith only [hi,hj,hp.centers _ _ h,(p i.1).start,(p j.1).start,
    Collision.Ring.radius_le_two_norm ((p i.1).x-(p j.1).x)]

theorem subsequent (ht : 100 ≤ t) (h : i.1 = j.1) (hh : i ≠ j)
    (he : j.2.val ≤ i.2.val) :
    100 * reach p d t i ≤ reach p d t j := by
  obtain ⟨i,a⟩ := i
  obtain ⟨j,b⟩ := j
  change i = j at h
  subst j
  have ha : b.val < a.val := lt_of_le_of_ne he fun hv => hh (congrArg (Sigma.mk i) (Fin.ext hv.symm))
  exact Chart.shrink (p i) ht (Nat.succ_lt_succ ha)

def shellOf (p : I → Spot) (d : I → ℕ) (t : ℝ) (i : Position d) :=
  {x | reach p d t i/16 ≤ dist (p i.1).x x ∧ dist (p i.1).x x ≤ 6 * reach p d t i}

theorem previous (hp : Wide p) (ht : 100 ≤ t) (hh : i ≠ j)
    (he : j.2.val ≤ i.2.val) (hx : x ∈ shellOf p d t j) :
    6 * reach p d t i < dist (p i.1).x x := by
  have h₀ : 4 ≤ t := by linarith
  by_cases h : i.1 = j.1
  · have ha : (p i.1).x = (p j.1).x := congrArg (fun z => (p z).x) h
    rw [ha]
    linarith only [subsequent (p := p) ht h hh he,hx.1,reach_pos p h₀ i]
  linarith only [different hp ht h,hx.2,reach_pos p h₀ i,reach_pos p h₀ j,
    dist_triangle_right (p i.1).x (p j.1).x x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
