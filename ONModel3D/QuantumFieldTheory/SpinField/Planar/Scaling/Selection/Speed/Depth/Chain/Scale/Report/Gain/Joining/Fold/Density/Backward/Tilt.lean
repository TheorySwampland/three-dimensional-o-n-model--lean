module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Response
import Mathlib.Tactic.Ring

/-! Differentiate a formal exponential and its normalized quotient. A single variation of the exponent gives the conditional covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Finset PowerSeries WordJet
open scoped Classical

variable {ι : Type} {f g : ℝ → Direction} {u v : Direction}

open WordJet.Shield (tilt tilt_zero tilt_add tilt_coeff tilt_unit)
open Actual.Ancestor.Marginal.Grade (mean quotient constant_mean)
open UniqueCFT.Report (Law)

private theorem exponential (hv : constantCoeff v = 0) : Rate (fun t : ℝ => tilt (t • v)) v := by
  intro n
  let a (i : ℕ) := coeff n (C (coeff i (PowerSeries.exp ℝ)) * v^i)
  have he (t : ℝ) : coeff n (tilt (t • v)) =
      ∑ i ∈ range (n+2), t^i • a i := by
    have ht : constantCoeff (t • v) = 0 := by rw [PowerSeries.smul_eq_C_mul,map_mul,hv,mul_zero]
    rw [tilt_coeff ht (Nat.le_succ n),map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_pow,mul_smul_comm,map_smul]
  have hh : coeff n v = ∑ i ∈ range (n+2), if i = 1 then a i else 0 := by
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr (by omega))]
    simp [a,coeff_exp]
  simp_rw [he,hh]
  exact HasDerivAt.fun_sum fun i _ => Potential.Variation.monomial i (a i)

theorem tilt_rate (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) :
    Rate (fun t : ℝ => tilt (u+t • v)) (tilt u * v) := by
  have h (t : ℝ) := tilt_add hu (show constantCoeff (t • v) = 0 by rw [PowerSeries.smul_eq_C_mul,map_mul,hv,mul_zero])
  simp_rw [h]
  exact (exponential hv).left _

variable {Ω : Type} [Fintype Ω] (p : Law Ω) {H V : Ω → Direction}

theorem mean_rate {f : ℝ → Ω → Direction} {g : Ω → Direction}
    (h : ∀ x, Rate (fun t => f t x) (g x)) : Rate (fun t => mean p (f t)) (mean p g) := by
  simp only [mean,PowerSeries.smul_eq_C_mul]
  exact Rate.sum (F := fun x t => C (p.mass x) * f t x) fun x _ => (h x).left _

private theorem cancel (z u v w : Direction) (hz : z*z⁻¹ = 1) :
    u*(v*z⁻¹) + z*(w*z⁻¹ - v*z⁻¹*(u*z⁻¹)) = w := by
  rw [mul_sub,mul_left_comm z w,mul_left_comm z (v*z⁻¹),mul_left_comm z u,hz,mul_one,mul_one]
  ring

theorem quotient_rate (hH : ∀ x, constantCoeff (H x) = 0) (hV : ∀ x, constantCoeff (V x) = 0)
    (u : Ω → Direction) :
    Rate (fun t : ℝ => quotient p (fun x => H x+t • V x) u)
      (quotient p H (V*u) - quotient p H u * quotient p H V) := by
  let W (t : ℝ) (x : Ω) := tilt (H x+t • V x)
  have hW (t) : constantCoeff (mean p (W t)) = 1 := by
    refine constant_mean p fun x => tilt_unit ?_
    rw [map_add,PowerSeries.smul_eq_C_mul,map_mul,hH,hV,mul_zero,add_zero]
  have h₀ : W 0 = fun x => tilt (H x) := by funext x; simp only [W,zero_smul,add_zero]
  have hm : Rate (fun t => mean p (W t)) (mean p (fun x => tilt (H x) * V x)) :=
    mean_rate p fun x => tilt_rate (hH x) (hV x)
  have hn : Rate (fun t => mean p (fun x => W t x * u x))
      (mean p (fun x => tilt (H x) * (V * u) x)) := by
    refine mean_rate p fun x => ?_
    rw [Pi.mul_apply,← mul_assoc]
    exact (tilt_rate (hH x) (hV x)).right _
  have hi (t) : mean p (W t) * (mean p (W t))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ ((hW t).trans_ne one_ne_zero)
  refine hm.solve hn hW (fun t => ?_) ?_
  · unfold quotient
    rw [mul_left_comm,hi,mul_one]
  have ha := hi 0
  rw [h₀] at ha
  simp only [quotient,zero_smul,add_zero,h₀]
  exact cancel _ _ _ _ ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
