module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Bound the number of retained stations assigned to one cell by the lattice diameter of their preimage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical Critical
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center center_gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match
open Recovery.Letter.Bump (mesh)
open Projection.Registration
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : ℝ} {M : Projection.Registration.Model F}
    {V : Finset Site} {N n : ℕ}

theorem lower {x y : Point 2} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    1/2*‖x-y‖ ≤ dist (Atlas.chart Atlas.north x) (Atlas.chart Atlas.north y) := by
  have h {a : Point 2} (ha : ‖a‖ ≤ 1) : 1/2 ≤ Atlas.unit a :=
    Folded.hemisphere ((Current.Multiple.radius_le_norm a).trans (by linarith only [ha]))
  have hh : (1:ℝ)/2 ≤ Real.sqrt (Atlas.unit x * Atlas.unit y) := by
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/2) (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_pos (Atlas.unit_pos _) (Atlas.unit_pos _)).le,pow_two]
    exact mul_le_mul (h hx) (h hy) (by norm_num) (Atlas.unit_pos _).le
  rw [Atlas.chart_dist]
  exact mul_le_mul hh (Current.Multiple.norm_le_radius _) (norm_nonneg _) (Real.sqrt_nonneg _)

theorem fiber {A : ℕ} (hn : 0 < n) (hV : V ⊆ box N) (hb : b < 1/2)
    (h : ∀ x : ↥V, ‖Letter.Period.Magnetic.Report.center (m := N) ⟨x.val,hV x.property⟩‖ + (Recovery.Letter.Bump.mesh N).val/2 ≤ b)
    (ha : 8*(1/(n:ℝ)) ≤ (A:ℝ) * (Recovery.Letter.Bump.mesh N).val) (y : Atlas.Cell n) :
    (V.filter fun i => assign hn N i = y).card ≤ (box A).card := by
  let S := V.filter fun i => assign hn N i = y
  by_cases hs : S.Nonempty
  · obtain ⟨j,hj⟩ := hs
    have near (i) (hi : i ∈ S) :
        ‖Stair.point N i‖ ≤ 1 ∧ dist (Atlas.chart Atlas.north (Stair.point N i)) y.center ≤
          2*(1/(n:ℝ)) := by
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
      have ht : ‖Stair.point N i‖ + (Recovery.Letter.Bump.mesh N).val/2 ≤ b := h ⟨i,h₁⟩
      exact ⟨(le_add_of_nonneg_right (half_pos (Recovery.Letter.Bump.mesh N).property).le).trans
        (ht.trans (hb.le.trans (by norm_num))),h₂ ▸ assignment hn N i⟩
    have map : S.image (fun i => i-j) ⊆ box A := by
      intro a ha'
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha'
      have hl := lower (near i hi).1 (near j hj).1
      have ht := dist_triangle_right (Atlas.chart Atlas.north (Stair.point N i))
        (Atlas.chart Atlas.north (Stair.point N j)) y.center
      have he : ‖Stair.point N i-Stair.point N j‖ = ‖i-j‖ * (Recovery.Letter.Bump.mesh N).val := by
        let x : Grid N := ⟨i,hV (Finset.mem_filter.mp hi).1⟩
        let z : Grid N := ⟨j,hV (Finset.mem_filter.mp hj).1⟩
        exact (center_gap x z).trans (div_eq_mul_inv _ _)
      rw [he] at hl
      apply mem_box_norm.mpr
      apply le_of_mul_le_mul_right _ (Recovery.Letter.Bump.mesh N).property
      linarith only [hl,ht,(near i hi).2,(near j hj).2,ha]
    have ht := Finset.card_le_card map
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun i => i-j)
      from fun _ _ h => sub_left_inj.mp h)] at ht
    exact ht
  change S.card ≤ _
  rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.card_empty]
  exact Nat.zero_le _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
