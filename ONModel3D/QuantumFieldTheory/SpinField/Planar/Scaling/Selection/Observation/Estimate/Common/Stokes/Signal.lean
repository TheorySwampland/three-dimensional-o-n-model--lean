module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Magnetic

/-! Resolve each magnetic window at a common integer prediction
radius. Normalizing by the reciprocal mesh costs at most one power
of the radius ratio per exterior spin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction MeasureTheory
open Thermal.Dose.Transport (magnet magnet_pos)
open Response (mesh mesh_val)

variable {ν : Mesh.Grid.Law} {n m L : ℕ} {h : ℝ}

theorem normalized (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n L : ℕ}, 1 ≤ L → L ≤ n →
      (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh n)).val * magnet ν L ≤
        B * ((n:ℝ)/L) := by
  obtain ⟨A,hA,hg⟩ := magnetic hν
  refine ⟨Real.sqrt A,by positivity,?_⟩
  intro n L hL hn
  have hn' : 0 < n := hL.trans hn
  have hm : meshRadius (mesh n) = n := by
    simp only [meshRadius,mesh_val hn',inv_inv,Nat.floor_natCast,max_eq_right (show 1 ≤ _ from hn')]
  have ha : (mesh n).val ≤ 1 := by
    rw [mesh_val hn']
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn')
  let Z := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh n)).val
  have he : Z * Singular.unit ν (mesh n) = 1 := by
    change amplitude ν (meshRadius (mesh n)) / (mesh n).val ^ 3 * _ = _
    rw [mesh_val hn',inv_pow,div_inv_eq_mul,mul_right_comm]
    simpa only [hm] using Singular.cancel_unit hν (mesh n)
  have h₀ := hg ha hL le_rfl (hn.trans_eq hm.symm)
  rw [mesh_val hn',mul_inv,inv_inv,← div_eq_mul_inv] at h₀
  have hp := (one_le_div (by exact_mod_cast (show 0 < L by omega) : (0:ℝ) < L)).mpr
    (Nat.cast_le.mpr hn)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hA.le]
  refine (mul_le_mul_of_nonneg_left h₀ (sq_nonneg Z)).trans ?_
  rw [mul_left_comm (Z^2),← mul_pow,he,one_pow,mul_one]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (3:ℝ)/2 ≤ 2)).trans_eq
      (Real.rpow_two _)) hA.le

private theorem shift_distance {a b u v : Site} (hL : 2 ≤ L)
    (hu : ‖u‖ ≤ L) (hv : ‖v‖ ≤ L) (hx : 24 * (L:ℝ) ≤ ‖a-b‖) :
    20 * (L:ℝ) < ‖(a+u)-(b+v)‖ := by
  have hb := norm_sub_le ((a+u)-(b+v)) (u-v)
  rw [show (a+u)-(b+v)-(u-v) = a-b by abel] at hb
  linarith [norm_sub_le u v,show (2:ℝ) ≤ L by exact_mod_cast hL]

theorem grid_distance {x : Fin m → Site} {v : Fin m → Site} {a : Site}
    (hℓ : 1 ≤ (n:ℝ)*h) (hL : 2 ≤ L) (hfit : 9*((n:ℝ)*h) ≤ L)
    (hx : ∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i - x j‖)
    (hy : ∀ i, 24*(L:ℝ) ≤ ‖a - x i‖) (hv : v ∈ grid m n h) :
    (∀ i j, i ≠ j → 20*(L:ℝ) < ‖(x+v) i - (x+v) j‖) ∧
      ∀ i, 20*(L:ℝ) < ‖a - (x+v) i‖ := by
  have he (i) : ‖v i‖ ≤ L := (window_norm hℓ (Fintype.mem_piFinset.mp hv i)).trans hfit
  refine ⟨fun i j hij => shift_distance hL (he i) (he j) (hx i j hij),fun i => ?_⟩
  simpa only [add_zero,Pi.add_apply] using shift_distance hL
    (by simp : ‖(0:Site)‖ ≤ (L:ℝ)) (he i) (hy i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
