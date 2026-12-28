module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen

/-! Separate a common eigenlevel and bound the complete signed
remainder by the two unscaled Hilbert norms. One radial step is
reserved so that no endpoint mass can remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Filter MeasureTheory
open Reheat.Reconstruction
open Reheat.Reconstruction.Moment (step variation total Regular weight weight_pos weight_pow)
open scoped Topology
open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Insertion
open Stress.Insertion.Radial hiding step
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ a : ℝ} {x y : Space G Δ}

variable {u v : Space G Δ} {e : ℝ} {s : ℕ → ℝ}

theorem perpendicular_norm (he : e ≤ a) (hx : Eigen G Δ e x)
    (hu : u-x ∈ (Radial.Band G Δ a)ᗮ) : ‖u-x‖^2 ≤ ‖u‖^2 := by
  have hz := hu _ (band_mono he hx.band)
  have hh := norm_add_sq_real x (u-x)
  rw [add_sub_cancel,hz] at hh
  linarith only [hh,sq_nonneg ‖x‖]

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
include hc hb

theorem split (he : e ≤ a) (hx : Eigen G Δ e x) (hy : Eigen G Δ e y)
    (hu : u-x ∈ (Radial.Band G Δ a)ᗮ) (hv : v-y ∈ (Radial.Band G Δ a)ᗮ) (k : ℕ) :
    ⟪u,flow G Δ (tick k) v⟫_ℝ - Moment.weight e k * ⟪x,y⟫_ℝ =
      ⟪u-x,flow G Δ (tick k) (v-y)⟫_ℝ := by
  have hu' := hu _ (band_mono he hy.band)
  have hv' := hv _ (band_mono he hx.band)
  rw [real_inner_comm] at hu'
  rw [inner_sub_left,← flow_symm hc hb (tick_unit k) x, hx _ (tick_unit k),
    real_inner_smul_left,hv',mul_zero,sub_zero,map_sub,hy _ (tick_unit k),
    inner_sub_right,real_inner_smul_right,tick_weight]
  rw [inner_sub_left,sub_eq_zero] at hu'
  rw [hu']

theorem reading (ha : 0 ≤ a) (he : e ≤ a) (hx : Eigen G Δ e x) (hy : Eigen G Δ e y)
    (hu : u-x ∈ (Radial.Band G Δ a)ᗮ) (hv : v-y ∈ (Radial.Band G Δ a)ᗮ)
    (hs : ∀ k, s k = (⟪u,flow G Δ (tick (k+1)) v⟫_ℝ -
      Moment.weight e k * (Moment.weight e 1 * ⟪x,y⟫_ℝ)) / Moment.weight a k) :
    Regular s ((‖u‖^2 + ‖v‖^2)/2) := by
  have hh := bounded hc hb ha hu hv
  refine mono (shift_regular hh (Moment.weight_pos a 1).le ?_) ?_
  · intro k
    rw [hs,← mul_assoc,← weight_add,split hc hb he hx hy hu hv,sample,weight_add]
    have hp := Moment.weight_pos a 1
    field_simp
  have hl : Moment.weight a 1 ≤ 1 := by
    rw [← tick_weight]
    exact Real.rpow_le_one (tick_unit _).1.le (tick_unit _).2 ha
  exact (mul_le_of_le_one_left (by positivity) hl).trans
    (div_le_div_of_nonneg_right
      (add_le_add (perpendicular_norm he hx hu) (perpendicular_norm he hy hv)) zero_le_two)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
