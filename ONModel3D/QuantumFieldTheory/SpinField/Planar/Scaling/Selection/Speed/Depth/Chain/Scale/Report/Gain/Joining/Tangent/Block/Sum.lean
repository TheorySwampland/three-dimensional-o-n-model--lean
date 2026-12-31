module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Decay.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the pair estimate for a signed stencil in the block.
If the radial exponent is at most one, compare each scaled pair
with the inverse-square shell envelope on the whole block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Block

open Critical MeasureTheory StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Equator.Window.Prediction (gap_cast)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match (near_sum)
open Recovery.Layer.Match.Sphere.Decay (rpow_sq power_sq)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Site → Ω → ℝ}
    {m : ℕ} {w : Site → ℝ} {Δ ζ C W : ℝ}

private theorem scale {b x : ℝ} (hx : 0 < x) (hb : x ≤ b) (he : Δ + ζ ≤ 1) :
    (b^Δ)^2 / x^(2*(Δ+ζ)) ≤ (b^2 / (b^ζ)^2) / x^2 := by
  have hb' := hx.trans_le hb
  have h := power_sq he ((one_le_div hx).mpr hb)
  rw [Real.div_rpow hb'.le hx.le,div_pow,Real.rpow_add hb',mul_pow,div_pow] at h
  rw [← rpow_sq _ hx]
  refine (le_div_iff₀ (sq_pos_of_pos hx)).mpr ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hb' ζ))]
  rw [div_le_div_iff₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hx (Δ+ζ))) (sq_pos_of_pos hx)] at h
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hx (Δ+ζ)))]
  linarith only [h]

private theorem spread {i j : Site} (hi : i ∈ box m) (hj : j ∈ box m) :
    Equator.Window.Prediction.gap i j ≤ 2*m := by
  have h := (norm_sub_le j i).trans (add_le_add (mem_box_norm.mp hj) (mem_box_norm.mp hi))
  rw [← dist_eq_norm,← gap_cast,← two_mul] at h
  exact_mod_cast h

private theorem expand (hX : ∀ i, MemLp (X i) 2 μ) (a : ℝ) :
    (∫ ω, (∑ i ∈ box m, w i * (a * X i ω))^2 ∂μ) =
      ∑ i ∈ box m, ∑ j ∈ box m, w i * w j * (a^2 * ∫ ω, X i ω * X j ω ∂μ) := by
  have hi (i j : Site) : Integrable (fun ω =>
      w i * (a * X i ω) * (w j * (a * X j ω))) μ := by
    refine (((hX i).integrable_mul (hX j)).const_mul (w i * w j * a^2)).congr
      (ae_of_all _ fun ω => ?_)
    simp only [Pi.mul_apply]
    ring
  simp only [sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; ring)

theorem sum (he : Δ + ζ ≤ 1) (hC : 0 ≤ C) (hX : ∀ i, MemLp (X i) 2 μ)
    (hp : ∀ i j, |∫ ω, X i ω * X j ω ∂μ| ≤ C / (1+‖j-i‖)^(2*(Δ+ζ)))
    (hw : ∀ i ∈ box m, |w i| ≤ W / (width m:ℝ)^3) :
    (∫ ω, (∑ i ∈ box m, w i * ((width m:ℝ)^Δ * X i ω))^2 ∂μ) ≤
      26 * W^2 * C / ((width m:ℝ)^ζ)^2 := by
  let b := (width m:ℝ)
  have hb : 0 < b := Nat.cast_pos.mpr (width_pos m)
  let K := (W / b^3)^2
  let D := b^2 / (b^ζ)^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hK : 0 ≤ K := sq_nonneg _
  rw [expand hX]
  have hs (i : Site) (hi : i ∈ box m) :
      (∑ j ∈ box m, w i * w j * ((b^Δ)^2 * ∫ ω, X i ω * X j ω ∂μ)) ≤
        26 * (1+↑(2*m:ℕ)) * (K * (C*D)) := by
    refine le_trans ?_ (near_sum (box m) i (2*m) (mul_nonneg hK (mul_nonneg hC hD)))
    refine Finset.sum_le_sum fun j hj => ?_
    have hd := spread hi hj
    have hx : 1+(Equator.Window.Prediction.gap i j:ℝ) ≤ b := by
      unfold b width
      exact_mod_cast (show 1+Equator.Window.Prediction.gap i j ≤ 2*m+1 by omega)
    rw [ite_eq_left hd]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (b^Δ))]
    have hw' : |w i| * |w j| ≤ K := by
      rw [show K = _ from sq (W / b^3)]
      exact mul_le_mul (hw i hi) (hw j hj) (abs_nonneg _) ((abs_nonneg _).trans (hw i hi))
    rw [mul_div_assoc,mul_div_assoc]
    refine mul_le_mul hw' ?_ (by positivity) hK
    have hp' := hp i j
    rw [← dist_eq_norm,← gap_cast] at hp'
    refine (mul_le_mul_of_nonneg_left hp' (sq_nonneg _)).trans ?_
    rw [← mul_div_assoc,mul_comm _ C,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (scale (by positivity) hx he) hC
  refine (Finset.sum_le_sum hs).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,box_card,show 2*m+1 = width m from rfl,Nat.cast_pow,
    show 1+↑(2*m:ℕ) = b by unfold b width; push_cast; ring]
  unfold K D b
  unfold b at hb
  field_simp

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
