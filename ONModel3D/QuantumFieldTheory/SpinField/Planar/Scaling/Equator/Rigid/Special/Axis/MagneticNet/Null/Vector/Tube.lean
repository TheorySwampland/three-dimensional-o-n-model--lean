module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Vector.Scalar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Vector

/-! Contractive continued matrix coefficients on the upper half-plane
give a vector continuation, including strong continuity on the real axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open UniqueCFT.Diamond.Domain (TubeAxis UpperBound)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem axis_of_scalar (V : ℝ → H →L[ℂ] H) (hv : ∀ t, Isometry (V t))
    (hs : ∀ x y, ∃ f : ℂ → ℂ, UpperBound f (‖x‖ * ‖y‖) ∧
      ∀ t : ℝ, f t = ⟪x, V t y⟫_ℂ) :
    ∃ A : TubeAxis H, ∀ t : ℝ, A.act t = V t := by
  choose f hf he using hs
  obtain ⟨U, hu, hb, hreal⟩ := scalar_realization V f hf he
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hhol (y : H) : DifferentiableOn ℂ (fun z => U z y) {z : ℂ | 0 < z.im} :=
    differentiable_of_inner ho (fun z hz => hb z (le_of_lt hz) y)
      (fun x => (hf x y).hol.congr (fun z hz => hu z (le_of_lt hz) x y))
  refine ⟨⟨U, fun y => ⟨hhol y, ?_, fun z hz => hb z hz y⟩⟩, hreal⟩
  intro z hz
  rcases eq_or_lt_of_le (show 0 ≤ z.im from hz) with hzero | hpos
  · have hzEq : (z.re : ℂ) = z := Complex.ext rfl hzero
    let v := V z.re y
    have hvU : U z y = v := by
      have hv' : U (z.re : ℂ) y = v := DFunLike.congr_fun (hreal z.re) y
      rwa [hzEq] at hv'
    have hvn : ‖v‖ = ‖y‖ := by
      simpa only [v, map_zero, dist_zero_right] using (hv z.re).dist_eq y 0
    have hfz : f v y z = ⟪v, v⟫_ℂ :=
      (congrArg (f v y) hzEq.symm).trans (he v y z.re)
    have hre : (f v y z).re = ‖v‖ ^ 2 := by
      rw [hfz]
      change RCLike.re ⟪v, v⟫_ℂ = _
      rw [← norm_sq_eq_re_inner]
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    have hε' : 0 < ε ^ 2 / 2 := div_pos (pow_pos hε _) (by norm_num)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp ((hf v y).cont z hz) _ hε'
    refine ⟨δ, hδ, fun w hw hd => ?_⟩
    have hd' := hδ' hw hd
    rw [dist_eq_norm] at hd'
    have hr := (Complex.abs_re_le_norm (f v y w - f v y z)).trans_lt hd'
    rw [Complex.sub_re, hre] at hr
    have hnorm := pow_le_pow_left₀ (norm_nonneg (U w y))
      ((hb w hw y).trans_eq hvn.symm) 2
    have hsq : ‖v - U w y‖ ^ 2 < ε ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hu w hw]
      change ‖v‖ ^ 2 - 2 * (f v y w).re + ‖U w y‖ ^ 2 < ε ^ 2
      linarith [(abs_lt.mp hr).1]
    rw [dist_comm, dist_eq_norm, hvU]
    nlinarith [norm_nonneg (v - U w y)]
  · exact ((hhol y z hpos).differentiableAt (ho.mem_nhds hpos)).continuousAt.continuousWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
