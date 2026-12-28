module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Slice

/-! The projection error vanishes at positive heat time as the band
endpoint tends to infinity. This passage uses no eigenbasis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy

open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Geometry Stress.Insertion
open Stress.Insertion.Radial Filter MeasureTheory Matrix
open Trigonometric (Equivariant)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit align)
open Crossing.Mobius (point)
open scoped InnerProductSpace Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p a b t : ℝ}
    {W : Submodule ℝ (Space G Δ)} {F : Point 2 → Space G Δ}
    {x y : Space G Δ} {Q : Tensor}

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) {δ : ℝ}

theorem tendsto_flow (hδ : 0 < δ) (ht : 0 < t) (hu : t < 1) (x : Space G Δ) :
    Tendsto (fun n : ℕ => flow G Δ t (cut hc hb (n*δ) x)) atTop (𝓝 (flow G Δ t x)) := by
  have hr : UnitRadius t := ⟨ht,hu.le⟩
  have hs : Tendsto (fun n : ℕ => t ^ ((n:ℝ)*δ) * (‖x‖ + ‖x‖)) atTop (𝓝 0) := by
    have ht' := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg ht.le δ)
      (Real.rpow_lt_one ht.le hu hδ)).mul_const (‖x‖+‖x‖)
    rw [zero_mul] at ht'
    exact ht'.congr fun n => by rw [mul_comm (n:ℝ),Real.rpow_mul ht.le,Real.rpow_natCast]
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ hs)
  intro n
  rw [dist_comm,dist_eq_norm,← map_sub]
  exact (Stress.Multiple.Expansion.orthogonal_decay hc hb (by positivity)
    hr (cut_perp hc hb ((n:ℝ)*δ) x)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
      (add_le_add le_rfl (cut_norm hc hb _ x))) (Real.rpow_nonneg ht.le _))

theorem tendsto_pair (hδ : 0 < δ) (ht : 0 < t) (hu : t < 1) (x y : Space G Δ) :
    Tendsto (fun n : ℕ =>
      ⟪cut hc hb (n*δ) x,flow G Δ t (cut hc hb (n*δ) y)⟫_ℝ)
      atTop (𝓝 ⟪x,flow G Δ t y⟫_ℝ) := by
  refine ((tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (tendsto_flow hc hb hδ ht hu y)).congr
    fun n => ?_
  have he := cut_perp hc hb (n*δ) x _ (band_invariant hc hb ⟨ht,hu.le⟩ _ _ (cut_mem hc hb _ y))
  rw [real_inner_comm,inner_sub_left] at he
  exact sub_eq_zero.mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy
end
