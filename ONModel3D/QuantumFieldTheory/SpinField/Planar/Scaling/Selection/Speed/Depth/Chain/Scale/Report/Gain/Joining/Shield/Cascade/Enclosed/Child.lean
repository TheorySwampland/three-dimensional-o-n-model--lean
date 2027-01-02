module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Apart
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Linarith

/-! Relative centers are differences of actual rounded sites. A strict margin in the continuum puts the full fourfold enlargement inside the parent's finite prediction box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Recovery.Strong
open Planar.Recovery (location)
open Stress.Fixed
open scoped Classical Topology

variable {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {b r R : Spacing} {x c : Point 2} {X : Field 2 → ℝ} {m : ℕ}

open Stress.Fixed.Gap.Compact (ApartAt)
open StatisticalMechanics (mem_move)

theorem child_contained (ha : Vanishing a)
    (hin : Critical.Interaction.radius (x-c) + 8*R.val < r.val) :
    ∀ᶠ k in atTop,
      StatisticalMechanics.move (snap (a k) x - snap (a k) c) (box (4*extent (a k) R)) ⊆ box (extent (a k) r) := by
  have hd : dist x c + 4*R.val < r.val := by
    rw [dist_eq_norm]
    linarith only [Collision.norm_le_radius (x-c),hin,show 0 < R.val from R.property]
  have he := (((round_center ha x).dist (round_center ha c)).add
    ((round_radius ha R).const_mul 4)).eventually_lt (round_radius ha r) hd
  filter_upwards [he] with k hk y hy
  let d := snap (a k) x - snap (a k) c
  have hd' : ‖d‖ + 4*(extent (a k) R:ℝ) < extent (a k) r := by
    apply (mul_lt_mul_iff_right₀ (a k).property).mp
    rw [mul_add,mul_left_comm _ (4:ℝ),show ‖d‖ = dist (snap (a k) x) (snap (a k) c)
      from (dist_eq_norm ..).symm,← lattice_dist]
    exact hk
  have hv : y - d ∈ box (4*extent (a k) R) := (mem_move d _).mp (by simpa [d] using hy)
  have hu := mem_box_norm.mp hv
  rw [Nat.cast_mul,Nat.cast_ofNat] at hu
  exact mem_box_norm.mpr ((norm_le_norm_sub_add y d).trans (by linarith only [hu,hd']))

theorem center_apart (ha : Vanishing a) {x : Fin m → Point 2} {R : Fin m → Spacing}
    (hsep : Pairwise fun i j => 30*((R i).val + (R j).val) <
      Critical.Interaction.radius (x i - x j)) (c : Point 2) :
    ∀ᶠ k in atTop, ApartAt (fun i => snap (a k) (x i) - snap (a k) c)
      (fun i => extent (a k) (R i)) := by
  filter_upwards [mesh_apart ha hsep] with k hk i j hij
  rw [dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm]
  exact hk hij

theorem enclosed_children (ha : Vanishing a) {x : Fin m → Point 2} {R : Fin m → Spacing}
    (hsep : Pairwise fun i j => 30*((R i).val + (R j).val) <
      Critical.Interaction.radius (x i - x j))
    (hin : ∀ i, Critical.Interaction.radius (x i - c) + 8*(R i).val < r.val) :
    ∀ᶠ k in atTop, (∀ i, 2 ≤ extent (a k) (R i)) ∧
      ApartAt (fun i => snap (a k) (x i) - snap (a k) c) (fun i => extent (a k) (R i)) ∧
      ∀ i, StatisticalMechanics.move (snap (a k) (x i) - snap (a k) c)
        (box (4*extent (a k) (R i))) ⊆ box (extent (a k) r) := by
  exact (eventually_all.mpr (fun i => (large ha (R i)).eventually_ge_atTop 2)).and
    ((center_apart ha hsep c).and (eventually_all.mpr fun i => child_contained ha (hin i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
