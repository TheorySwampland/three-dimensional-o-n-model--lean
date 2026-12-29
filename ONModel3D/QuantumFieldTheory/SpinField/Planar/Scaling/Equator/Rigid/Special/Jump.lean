module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Average

/-! # Translation of the magnetic sites with the velocity held fixed -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Stress Stress.Fixed.Construction QFTInfra.Foundation
open Selection Observation Estimate
open Ward Ward.Radial
open Trace.Source.Local.Report
open Discrete.Common
open Discrete.Common.Stokes (windowBox kernel grid)
open Response (mesh)
open Thermal.Dose.Transport (magnet magnet_pos)
open Gap.Compact (ProductControl)

variable {ν : Mesh.Grid.Law} {n m M L R : ℕ} {h A₀ B K Z : ℝ}
    {x : Fin m → Site} {v : Fin m → Point 2}

theorem displaced_error (hν : IsFreeBoundaryState betaChi ν)
    (hp : Leg.Prices ν L B) (hA : 0 < A₀) (hc : ProductControl ν A₀)
    (hx : ∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i-x j‖)
    (hw : ∀ i, ‖v i‖ ≤ (mesh n).val*M)
    (hr : R+1 ≤ L) {y : Fin m → Site} (hy : ∀ i, y i ∈ box R) (l : Fin m → Fin 2) :
    |work ν (mesh n) l (x+y) v - work ν (mesh n) l x v| ≤
      (m:ℝ) * (3 * ((M:ℝ) * ((m:ℝ) * 3 * (R:ℝ) * ((A₀ * (B * magnet ν L))^m / (L:ℝ)^2)))) := by
  let T := (m:ℝ) * 3 * R * ((A₀ * (B * magnet ν L))^m / (L:ℝ)^2)
  have he (i : Fin m) (j : Fin 3) :
      |v i j / (2*(mesh n).val) * Ward.jump ν l (x+y) i j -
        v i j / (2*(mesh n).val) * Ward.jump ν l x i j| ≤ M*T := by
    have ha : 0 < (mesh n).val := (mesh n).property
    have hb : |v i j / (2*(mesh n).val)| ≤ (M:ℝ)/2 := by
      rw [abs_div, abs_of_pos (mul_pos zero_lt_two ha), div_le_iff₀ (mul_pos zero_lt_two ha)]
      rw [← Real.norm_eq_abs]
      exact ((norm_le_pi_norm _ j).trans (hw i)).trans_eq (by ring)
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul hb (hp.jump_move hν hA hc hx hr hy l i j)
      (abs_nonneg _) (by positivity)).trans_eq (by unfold T; ring)
  rw [work, work, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, ∑ _ : Fin 3, (M:ℝ)*T := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => he i j)
    _ = _ := by simp [T]

theorem drift_error (hν : IsFreeBoundaryState betaChi ν)
    (hp : Leg.Prices ν L B) (hA : 0 < A₀) (hc : ProductControl ν A₀)
    (hx : ∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i-x j‖)
    (hw : ∀ i, ‖v i‖ ≤ (mesh n).val*M)
    (hr : R+1 ≤ L) (hg : ∀ y ∈ grid m n h, ∀ i, y i ∈ box R)
    (hs : ∑ y ∈ windowBox n h, kernel n h y = 1)
    (hk : ∑ y ∈ windowBox n h, |kernel n h y| ≤ K) (hZ : 0 < Z)
    (l : Fin m → Fin 2) :
    Z^m * |average ν l x v n h - work ν (mesh n) l x v| ≤
      ((m:ℝ)^2*9*(K*A₀*B)^m) * (Z*magnet ν L)^m * ((M:ℝ)*R/(L:ℝ)^2) := by
  have hB := hp.positive
  have hM := magnet_pos hν (show 0 < L by omega)
  have he := average_error (fun y => work ν (mesh n) l (x+y) v) (work ν (mesh n) l x v) hs hk
    (by positivity : 0 ≤ (m:ℝ) * (3 * ((M:ℝ) * ((m:ℝ) * 3 * (R:ℝ) *
      ((A₀ * (B * magnet ν L))^m / (L:ℝ)^2)))))
    (fun y hy => displaced_error hν hp hA hc hx hw hr (hg y hy) l)
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg hZ.le _)).trans_eq
    (by simp only [mul_pow]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
