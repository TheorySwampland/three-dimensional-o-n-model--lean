module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Peak
import Mathlib.Tactic.Linarith

/-! The normalized ball for a local sensor fits the physical upper cutoff. A visit outside the inner window also satisfies the physical lower cutoff. -/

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
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (MeshScale)
open Chain.Scale.Report.Gain.Joining.Division (center)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable [Fintype I] (c : Chart m n H t p d)

namespace Chart

variable {k i₀ R : ℕ} {X : Point 2} {i : Position d}

open Chain.Scale.Report.Gain.Joining.Shield

theorem outer_window (hH : 100 ≤ H) (hR : (100:ℝ)*R ≤ H)
    (ht : 100 ≤ t) (i : Position d) :
    (Lattice.reach (4*c.u i) R + 1) * c.a (c.depth i) ≤ 5*reach p d t i := by
  obtain ⟨h₀,_,h₁⟩ := c.inner hH (by linarith only [ht]) i
  have hr := (mul_le_mul_of_nonneg_right hR (c.positive (c.depth i)).le).trans (c.lower i)
  rw [Lattice.reach,add_mul,add_mul,one_mul]
  linarith only [h₀,h₁,hr,c.positive (c.depth i)]

theorem inside_window (hH : 100 ≤ H) (hR : (100:ℝ)*R ≤ H)
    (ht : 100 ≤ t) (i : Position d)
    (hx : dist (axis (c.a (c.depth i)) (c.z i)) X ≤
      c.a (c.depth i) * Lattice.reach (4*c.u i) R) :
    dist (p i.1).x X ≤ 5*reach p d t i := by
  have h := c.outer_window hH hR ht i
  rw [add_mul,one_mul,mul_comm (Lattice.reach _ _)] at h
  have he := c.near i
  rw [dist_comm] at he
  exact (dist_triangle _ (axis (c.a (c.depth i)) (c.z i)) _).trans
    ((add_le_add he hx).trans (by rw [add_comm]; exact h))

theorem from_window (hH : 100 ≤ H) (hR : (100:ℝ)*R ≤ H)
    (ht : 100 ≤ t) (i : Position d)
    (hx : dist (axis (c.a (c.depth i)) (c.z i)) X ≤
      c.a (c.depth i) * Lattice.reach (4*c.u i) R)
    (hy : c.a (c.depth i) * (2*c.u i:ℕ) ≤ dist (axis (c.a (c.depth i)) (c.z i)) X) :
    Active p d t i X := by
  refine ⟨?_,c.inside_window hH hR ht i hx⟩
  obtain ⟨h₀,h₁,_⟩ := c.inner hH (by linarith only [ht]) i
  rw [mul_comm] at hy
  linarith only [h₀,h₁,c.near i,hy,c.positive (c.depth i),
    dist_triangle (axis (c.a (c.depth i)) (c.z i)) (p i.1).x X]

theorem span_le {u : ℝ} (hu : u ≤ H) (k i₀ : ℕ) (i : Position d) :
    u * (ruler m n k i₀).side (rawLevel k i₀ (c.depth i)) ≤ reach p d t i := by
  rw [c.at_raw_level]
  exact (mul_le_mul_of_nonneg_right hu (c.positive _).le).trans (c.lower i)

theorem radius_le (k i₀ : ℕ) (i : Position d) :
    4*reach p d t i ≤
      (4*c.u i:ℕ)*(ruler m n k i₀).side (rawLevel k i₀ (c.depth i)) := by
  rw [c.at_raw_level]
  push_cast
  linarith only [c.floor i]

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
