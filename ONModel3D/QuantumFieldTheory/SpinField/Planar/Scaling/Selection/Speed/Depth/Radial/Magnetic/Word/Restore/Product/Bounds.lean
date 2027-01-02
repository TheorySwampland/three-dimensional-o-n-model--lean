module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Level
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! All positions have comparable local grid sizes. The fine support fits well inside the coarse inner window and the complete exploration fits in a small ball. -/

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

theorem floor (i : Position d) : reach p d t i ≤ c.a (c.depth i) * c.u i := by
  rw [c.round]
  exact (div_le_iff₀' (c.positive _)).mp (Nat.le_ceil _)

theorem ceil (ht : 4 ≤ t) (i : Position d) :
    c.a (c.depth i) * c.u i ≤ reach p d t i + c.a (c.depth i) := by
  rw [c.round]
  have ha := c.positive (c.depth i)
  refine (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
    (div_nonneg (reach_pos p ht i).le ha.le)).le ha.le).trans_eq ?_
  rw [mul_add,mul_div_cancel₀ _ ha.ne',mul_one]

theorem large (i : Position d) : H ≤ c.u i :=
  (mul_le_mul_iff_right₀ (c.positive _)).mp
    ((mul_comm _ _).trans_le ((c.lower i).trans (c.floor i)))

theorem small (ht : 4 ≤ t) (i : Position d) : (c.u i:ℝ) ≤ H * width m + 1 := by
  refine (mul_le_mul_iff_right₀ (c.positive (c.depth i))).mp ?_
  rw [mul_add,mul_one,mul_comm _ (H*_)]
  exact (c.ceil ht i).trans (add_le_add (c.upper i) le_rfl)

theorem inner (hH : 100 ≤ H) (ht : 4 ≤ t) (i : Position d) :
    100*c.a (c.depth i) ≤ reach p d t i ∧
    2*reach p d t i ≤ (2*c.u i:ℕ) * c.a (c.depth i) ∧
    (4*c.u i:ℕ) * c.a (c.depth i) ≤ 41/10 * reach p d t i := by
  have hs := (mul_le_mul_of_nonneg_right hH (c.positive (c.depth i)).le).trans (c.lower i)
  refine ⟨hs,?_,?_⟩
  · push_cast
    linarith only [c.floor i]
  push_cast
  linarith only [c.ceil ht i,hs,reach_pos p ht i]

omit [Fintype I] in
theorem fine_support (i : Position d) {y : Point 2}
    (hy : y ∈ annuli p t d i) :
    reach p d t i / 8 ≤ dist (p i.1).x y ∧
      dist (p i.1).x y ≤ 5 * reach p d t i / 4 := by
  rw [dist_comm,dist_eq_norm]
  have h₁ : reach p d t i / 4 < Critical.Interaction.radius (y-(p i.1).x) := hy.1
  have h₂ : Critical.Interaction.radius (y-(p i.1).x) < 5*reach p d t i / 4 := hy.2
  exact ⟨by linarith only [h₁,Collision.Ring.radius_le_two_norm (y-(p i.1).x)],
    (Collision.norm_le_radius _).trans h₂.le⟩

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
