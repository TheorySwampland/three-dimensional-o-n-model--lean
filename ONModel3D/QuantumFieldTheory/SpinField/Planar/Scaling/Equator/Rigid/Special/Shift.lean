module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Point
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Strain

/-! The smoothing radius need only fit inside a magnetic displacement
window. Its cost is uniform in the velocity of every leg. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation
open Selection Selection.Observation.Estimate
open Ward
open Ward.Radial (Controlled)
open Ward.Stream (active reading)
open Discrete.Common
open Discrete (Raw)
open Discrete.Change (smooth)
open Thermal.Dose.Transport (magnet)
open Response (mesh)

variable {ν : Mesh.Grid.Law} {m n w₀ r M q R L : ℕ} {B D A₀ Z u w B₀ : ℝ}
    {x : Fin m → Site} {v : Fin m → Point 2} {A : Stokes.Potential} {U : Raw}

private theorem mean_le (f : Site → ℝ) (b E : ℝ) (hf : ∀ s ∈ box q, |f s-b| ≤ E) :
    |((box q).card : ℝ)⁻¹ * ∑ s ∈ box q, f s - b| ≤ E := by
  have hq : (0:ℝ) < (box q).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,Displacement.origin_mem q⟩)
  have he : ((box q).card : ℝ)⁻¹ * ∑ s ∈ box q, f s - b =
      ((box q).card : ℝ)⁻¹ * ∑ s ∈ box q, (f s-b) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ hq.ne']
  rw [he,abs_mul,abs_of_pos (inv_pos.mpr hq),inv_mul_le_iff₀ hq]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hf).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]))

theorem smooth_error (hν : IsFreeBoundaryState betaChi ν) (hU : Mesh.Local ν U w₀ B₀)
    (hp : Leg.Prices ν L B) (hA : 0 < A₀) (hc : Gap.Compact.ProductControl ν A₀)
    (hw : 0 ≤ w) (e : Probe n r M w u x v A)
    (hx : ∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i-x j‖)
    (hy : ∀ y ∈ active M r x, ∀ i, 24*(L:ℝ) ≤ ‖y-x i‖)
    (hr : R ≤ L) (hq : q ≤ R) (hZ : 0 < Z)
    (hD : 0 < D) (hp₀ : 0 < u)
    (hu : Controlled U A n L (D*(Stream.cost m*u^(-13:ℝ)))) (l : Fin m → Fin 2) :
    Z^m * |reading ν (mesh n) (smooth q U) l x M A - reading ν (mesh n) U l x M A| ≤
      ((m:ℝ)*3*A₀*D*Stream.cost m*(A₀*B)^m) * (Z*magnet ν L)^m *
        ((box M).card * (R:ℝ) * u^(-13:ℝ) / (L:ℝ)^4) := by
  have hcost := Stream.cost_pos m
  have hd : 0 < D*(Stream.cost m*u^(-13:ℝ)) := by positivity
  have hs (s : Site) (h : s ∈ box q) : -s ∈ box R :=
    mem_box_norm.mpr ((norm_neg _).le.trans ((mem_box_norm.mp h).trans (Nat.cast_le.mpr hq)))
  rw [reading_smooth hν hU]
  refine (mul_le_mul_of_nonneg_left
    (mean_le _ _ _ (fun s h => reading_change hν hp hA hc hw e hx hy hr
      (v := fun _ => -s) (fun _ => hs s h) hd hu l)) (pow_nonneg hZ.le _)).trans_eq ?_
  simp only [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
