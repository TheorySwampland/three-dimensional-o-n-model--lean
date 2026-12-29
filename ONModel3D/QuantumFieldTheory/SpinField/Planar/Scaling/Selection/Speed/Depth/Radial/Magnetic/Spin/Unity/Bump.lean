module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Abel

/-! Rescale the existing smooth lattice partition and shift its
individual test away from the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity

open Critical MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Stress.Fixed.Construction.Mesh.Root (embed)
open OrderedPhase.Wick (tile tile_apply hasSum_tile hasCompactSupport_tile tsupport_tile_subset)

theorem latticePoint_eq (l : ℝ) (i : Site) : latticePoint l i = l • embed i := rfl

/-- The same translated test works at every center in the lattice of spacing (L). -/
theorem exists_bump {L : ℕ} (hL : 0 < L) :
    ∃ ψ : RealTest, (∀ x, 0 ≤ ψ x) ∧ 0 < (∫ x, ψ x) ∧ HasCompactSupport ⇑ψ ∧
      0 ∉ tsupport ⇑ψ ∧ tsupport ⇑ψ ⊆ {x | Critical.Interaction.radius x < 16*(L:ℝ)} ∧
      tsupport ⇑ψ ⊆ {x | ‖x‖ ≤ 5*(L:ℝ)} ∧
      ∀ y : Point 2, HasSum (fun i : Site => ψ (y-(L:ℝ) • embed i)) 1 := by
  obtain ⟨f,hf,hb,hout,hsum⟩ := OrderedPhase.Wick.exists_partition_bump
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  let k : Site := fun _ => 3
  let ψ := tile f (L:ℝ) hL' k
  have hnn (y : Point 2) : 0 ≤ ψ y := (hb _).1
  have hcomp : HasCompactSupport ⇑ψ := hasCompactSupport_tile hf hL' k
  have hball : tsupport ⇑ψ ⊆ Metric.closedBall (latticePoint (L:ℝ) k) (2*(L:ℝ)) :=
    tsupport_tile_subset hout hL' k
  have hcoord (j : Fin 3) : ‖latticePoint (L:ℝ) k j‖ = 3*(L:ℝ) := by
    change ‖(L:ℝ) * ((3:ℤ):ℝ)‖ = _
    rw [Int.cast_ofNat,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_comm _ _
  have hcenter : ‖latticePoint (L:ℝ) k‖ = 3*(L:ℝ) := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (hcoord j).le) ?_
    rw [← hcoord 0]
    exact norm_le_pi_norm _ _
  have haway : 0 ∉ tsupport ⇑ψ := by
    intro h
    have hb' := Metric.mem_closedBall.mp (hball h)
    rw [dist_zero_left,hcenter] at hb'
    linarith only [hL',hb']
  have hsupport {x : Point 2} (hx : x ∈ tsupport ⇑ψ) : ‖x‖ ≤ 5*(L:ℝ) := by
    have hx' := Metric.mem_closedBall.mp (hball hx)
    rw [dist_eq_norm] at hx'
    linarith only [norm_le_norm_sub_add x (latticePoint (L:ℝ) k),hcenter,hx']
  have hpart (y : Point 2) : HasSum (fun i : Site => ψ (y-(L:ℝ) • embed i)) 1 := by
    have he :
        (fun i : Site => tile f (L:ℝ) hL' i (y-latticePoint (L:ℝ) k)) =
          fun i => ψ (y-(L:ℝ) • embed i) := by
      funext i
      change tile f (L:ℝ) hL' i _ = tile f (L:ℝ) hL' k _
      simp only [tile_apply,latticePoint_eq]
      congr 2
      abel
    rw [← he]
    exact hasSum_tile hsum hL' _
  have hp : ∃ y, ψ y ≠ 0 := by
    by_contra! h
    have hp := (hpart 0).tsum_eq
    simp only [h,tsum_zero,zero_ne_one] at hp
  obtain ⟨y,hy⟩ := hp
  refine ⟨ψ,hnn,ψ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcomp hnn hy,
    hcomp,haway,?_,fun _ hx => hsupport hx,hpart⟩
  intro x hx
  change Critical.Interaction.radius x < 16*(L:ℝ)
  exact (Collision.Ring.radius_le_two_norm x).trans_lt (by linarith only [hsupport hx,hL'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity
end
