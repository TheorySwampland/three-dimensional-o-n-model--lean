module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Profile

/-! # Cost of replacing the moving window by a central difference

Averaging over a cell keeps the Lipschitz bound of the first derivative.
The mean value theorem compares the derivative at a site with one central
difference, and the number of sites gives the total cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial

open Critical NonGaussian Stress Stress.Fixed Stress.Fixed.Construction MeasureTheory
open QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative axisDerivative_tile exists_test_lipschitz_bound tile
  tile_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Discrete.Common.Stokes (kernel)
open Response (mesh mesh_val)
open Response.Probe (window profile)
open Construction.Displacement renaming step → axisStep
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

private theorem window_slope {h : ℝ} (hh : 0 < h) (j : Fin 3) (x : Point 2) :
    axisDerivative j (window h) x =
      (h^3)⁻¹ * (h⁻¹ * axisDerivative j (window 1) (h⁻¹ • x)) := by
  have hz : latticePoint h 0 = 0 := by ext; simp [latticePoint]
  rw [Response.Probe.window_eq_tile hh, map_smul, axisDerivative_tile, smul_apply, smul_apply,
    tile_apply, hz, sub_zero, smul_eq_mul, smul_eq_mul]

private theorem average_lipschitz (g : RealTest) {L : ℝ}
    (hg : ∀ x y : Point 2, |g x - g y| ≤ L * ‖x-y‖) (r : ℝ) (x y : Point 2) :
    |Response.Cell.average g r x - Response.Cell.average g r y| ≤ L * ‖x-y‖ := by
  have hi (z : Point 2) : IntegrableOn (fun t : Point 2 => g (z + r • t)) Response.Cell.cube :=
    ContinuousOn.integrableOn_compact Response.Cell.compact_cube
      (g.continuous.comp (by fun_prop : Continuous fun t : Point 2 => z + r • t)).continuousOn
  unfold Response.Cell.average
  rw [← integral_sub (hi x) (hi y), ← Real.norm_eq_abs]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun t : Point 2 => g (x + r • t) - g (y + r • t))
    Response.Cell.compact_cube.measure_lt_top
    (C := L * ‖x-y‖) (fun t _ => by
      simpa only [add_sub_add_right_eq_sub, Real.norm_eq_abs] using hg (x + r • t) (y + r • t))
  rwa [Response.Cell.cube_mass, mul_one] at hb

private theorem slope_lipschitz :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Spacing) (h : ℝ), 0 < h → ∀ (j : Fin 3) (x y : Point 2),
      |axisDerivative j (profile b h) x - axisDerivative j (profile b h) y| ≤
        C / h^5 * ‖x-y‖ := by
  choose C hC hb using fun j : Fin 3 =>
    exists_test_lipschitz_bound (axisDerivative j (window 1))
  refine ⟨∑ j, C j, Finset.sum_pos (fun j _ => hC j) Finset.univ_nonempty,
    fun b h hh j x y => ?_⟩
  have he (z : Point 2) : axisDerivative j (profile b h) z =
      Response.Cell.average (axisDerivative j (window h)) b.val z :=
    Response.Cell.probe_derivative j (window h) (Response.Probe.compact_bump h) b.val z
  rw [he, he]
  refine average_lipschitz _ (fun u v => ?_) _ _ _
  have hj : C j ≤ ∑ i, C i :=
    Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ j)
  have hu := hb j (h⁻¹ • u) (h⁻¹ • v)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), Real.norm_eq_abs] at hu
  rw [window_slope hh, window_slope hh, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < (h^3)⁻¹), abs_of_pos (inv_pos.mpr hh)]
  calc
    _ ≤ (h^3)⁻¹ * (h⁻¹ * (C j * (h⁻¹ * ‖u-v‖))) := by gcongr
    _ = C j / h^5 * ‖u-v‖ := by field_simp
    _ ≤ _ := by gcongr

private theorem central_slope (P : RealTest) (j : Fin 3) (x : Point 2) {b L : ℝ} (hb : 0 < b)
    (hL : 0 ≤ L)
    (hP : ∀ y : Point 2, |axisDerivative j P x - axisDerivative j P y| ≤ L * ‖x-y‖) :
    |-axisDerivative j P x - (2*b)⁻¹ *
      (P (x - b • (Pi.single j 1 : Point 2)) - P (x + b • (Pi.single j 1 : Point 2)))| ≤
        L * b := by
  let e : Point 2 := Pi.single j 1
  have he : ‖e‖ = 1 := by simp [e, Pi.norm_single]
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => P (x + s • e)) (axisDerivative j P (x + t • e)) t := by
    have hs : HasDerivAt (fun s : ℝ => x + s • e) e t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add x
    exact P.differentiableAt.hasFDerivAt.comp_hasDerivAt t hs
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => P (x + s • e))
    (fun s => axisDerivative j P (x + s • e)) (by linarith : -b < b)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  have hq : -axisDerivative j P x - (2*b)⁻¹ * (P (x - b • e) - P (x + b • e)) =
      -(axisDerivative j P x - axisDerivative j P (x + t • e)) := by
    rw [hs, neg_smul, ← sub_eq_add_neg, show b - -b = 2*b by ring]
    ring
  rw [hq, abs_neg]
  refine (hP _).trans (mul_le_mul_of_nonneg_left ?_ hL)
  rw [sub_add_cancel_left, norm_neg, norm_smul, he, mul_one, Real.norm_eq_abs]
  exact abs_le.mpr ⟨ht.1.le, ht.2.le⟩

private theorem position_step (b : Spacing) (v : Site) (j : Fin 3) :
    Stress.position b (v + axisStep j) =
        Stress.position b v + b.val • (Pi.single j 1 : Point 2) ∧
      Stress.position b (v - axisStep j) =
        Stress.position b v - b.val • (Pi.single j 1 : Point 2) := by
  constructor <;> funext i <;> by_cases hi : i = j <;>
    simp [Stress.position, Construction.Displacement.step, hi, mul_add, mul_sub]

private theorem wide_card {n : ℕ} {h : ℝ} (hℓ : 1 ≤ (n:ℝ)*h) :
    ((wide n h).card : ℝ) ≤ (21 * ((n:ℝ)*h))^3 := by
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 8*((n:ℝ)*h) by linarith)
  rw [wide, box_card]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

/-- The moving window and the central difference of the kernel have a
summable distance of order one over n times the square of the width. -/
theorem moving_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ h : ℝ, 0 < h → 1 ≤ (n:ℝ)*h →
      ∀ j : Fin 3, ∑ v ∈ wide n h, |moving n h j v - central n h j v| ≤
        C / ((n:ℝ)*h^2) := by
  obtain ⟨C, hC, hb⟩ := slope_lipschitz
  refine ⟨21^3 * C, by positivity, fun n hn h hh hℓ j => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp (v : Site) : |moving n h j v - central n h j v| ≤ (n:ℝ)⁻¹^4 * (C / h^5) := by
    have hm := (mesh n).property
    have hs := central_slope (profile (mesh n) h) j (Stress.position (mesh n) v) hm
      (by positivity : 0 ≤ C / h^5) (fun y => hb (mesh n) h hh j _ y)
    have he : moving n h j v - central n h j v = (mesh n).val^3 *
        (-axisDerivative j (profile (mesh n) h) (Stress.position (mesh n) v) -
          (2*(mesh n).val)⁻¹ *
            (profile (mesh n) h (Stress.position (mesh n) v -
                (mesh n).val • (Pi.single j 1 : Point 2)) -
              profile (mesh n) h (Stress.position (mesh n) v +
                (mesh n).val • (Pi.single j 1 : Point 2)))) := by
      unfold moving central kernel
      rw [(position_step _ _ _).1, (position_step _ _ _).2]
      ring
    rw [he, abs_mul, abs_of_pos (pow_pos hm 3)]
    refine (mul_le_mul_of_nonneg_left hs (pow_pos hm 3).le).trans_eq ?_
    rw [mesh_val hn]
    ring
  refine (Finset.sum_le_sum fun v _ => hp v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (wide_card hℓ) (by positivity)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
