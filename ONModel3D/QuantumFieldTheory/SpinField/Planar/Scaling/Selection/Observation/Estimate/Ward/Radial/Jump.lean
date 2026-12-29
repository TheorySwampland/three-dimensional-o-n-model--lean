module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Average

/-! # Removal of the magnetic average from the centered translation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Stress Stress.Fixed.Construction QFTInfra.Foundation
open Equator.Trace.Source.Local.Report
open OrderedPhase.Wick (axisDerivative)
open Discrete.Common.Stokes (windowBox kernel grid)
open Response (mesh mesh_val)
open Construction.Displacement renaming step → axisStep

variable {ν : Mesh.Grid.Law} {n m : ℕ} {h : ℝ}

open Discrete.Common
open Discrete.Common.Stokes (factor probe pairing linearArray full)
open Ward.Stream (active reading Experiment)

variable {M r k : ℕ} {w d u : ℝ} {x : Fin m → Site} {A : Stokes.Potential}

open Thermal.Dose.Transport (magnet magnet_pos)
open Gap.Compact (ApartAt ProductControl)
open Discrete.Cover.Increment (grid_distance)

variable {A₀ B C K Z E : ℝ} {L R : ℕ}

def displaced (ν : Mesh.Grid.Law) (l : Fin m → Fin 2) (x v : Fin m → Site) :=
  ∑ i, ∑ j, (x i j:ℝ) / 2 * Ward.jump ν l (x+v) i j

theorem coord (hw : ∀ i, ‖Detector.point (mesh n) (x i)‖ ≤ (mesh n).val*M)
    (i : Fin m) (j : Fin 3) : |(x i j:ℝ)| ≤ M := by
  have he := (norm_le_pi_norm (Detector.point (mesh n) (x i)) j).trans (hw i)
  rw [Real.norm_eq_abs,Detector.point,abs_mul,abs_of_pos (mesh n).property] at he
  exact le_of_mul_le_mul_left he (mesh n).property

theorem displaced_error (hν : IsFreeBoundaryState betaChi ν)
    (hp : Leg.Prices ν L B) (hA : 0 < A₀) (hc : ProductControl ν A₀)
    (hx : ∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i-x j‖)
    (hw : ∀ i, ‖Detector.point (mesh n) (x i)‖ ≤ (mesh n).val*M)
    (hr : R+1 ≤ L) {v : Fin m → Site} (hv : ∀ i, v i ∈ box R) (l : Fin m → Fin 2) :
    |displaced ν l x v - Estimate.velocity ν l x| ≤
      (m:ℝ) * (3 * ((M:ℝ) * ((m:ℝ) * 3 * (R:ℝ) * ((A₀ * (B * magnet ν L))^m / (L:ℝ)^2)))) := by
  let T := (m:ℝ) * 3 * R * ((A₀ * (B * magnet ν L))^m / (L:ℝ)^2)
  have he (i : Fin m) (j : Fin 3) :
      |(x i j:ℝ) / 2 * Ward.jump ν l (x+v) i j - Estimate.displacement ν l i j x| ≤ M*T := by
    change |(x i j:ℝ)/2 * _ - (x i j:ℝ)/2 * Ward.jump ν l x i j| ≤ _
    rw [← mul_sub,abs_mul,abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ))]
    exact (mul_le_mul (div_le_div_of_nonneg_right (coord hw i j) zero_le_two)
      (hp.jump_move hν hA hc hx hr hv l i j) (abs_nonneg _) (by positivity)).trans_eq
      (by unfold T; ring)
  rw [displaced,Estimate.velocity,← Finset.sum_sub_distrib]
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
    (hw : ∀ i, ‖Detector.point (mesh n) (x i)‖ ≤ (mesh n).val*M)
    (hr : R+1 ≤ L) (hg : ∀ v ∈ grid m n h, ∀ i, v i ∈ box R)
    (hs : ∑ v ∈ windowBox n h, kernel n h v = 1)
    (hk : ∑ v ∈ windowBox n h, |kernel n h v| ≤ K) (hZ : 0 < Z)
    (l : Fin m → Fin 2) :
    Z^m * |drift ν l x n h - Estimate.velocity ν l x| ≤
      ((m:ℝ)^2*9*(K*A₀*B)^m) * (Z*magnet ν L)^m * ((M:ℝ)*R/(L:ℝ)^2) := by
  have hB := hp.positive
  have hM := magnet_pos hν (show 0 < L by omega)
  have he := average_error (displaced ν l x) (Estimate.velocity ν l x) hs hk
    (by positivity : 0 ≤ (m:ℝ) * (3 * ((M:ℝ) * ((m:ℝ) * 3 * (R:ℝ) *
      ((A₀ * (B * magnet ν L))^m / (L:ℝ)^2)))))
    (fun v hv => displaced_error hν hp hA hc hx hw hr (hg v hv) l)
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg hZ.le _)).trans_eq
    (by simp only [mul_pow]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
