module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Action


/-! Multiply each step by a fixed scalar jet. If its constant
term is strictly contractive, summability of the powers holds on
an arbitrary graph space without a bound on higher coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open UniqueCFT.Rigidity.Arc (Jet)
open Power (diagonal shift pure)
open Module Finset
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {q : Jet ℂ n} {t : ℝ}


theorem shift_as_action (q : Jet ℂ n) :
    (shift q : Values n X →L[ℝ] Values n X) = Recovery.apply (pure q 1) := by
  refine ContinuousLinearMap.ext fun v => expand_ext fun f => ?_
  rw [Power.evaluate_shift,Power.swap]
  simp_rw [Power.evaluate_pure]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    one_apply_eq_self,mul_smul_comm,evaluate,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_comm]

theorem bounded_power (h : Jet.constant ℂ n q = (t:ℂ)) (ht : |t| < 1) :
    Summable fun j : ℕ => ‖(shift q : Values n X →L[ℝ] Values n X)^j‖ := by
  rw [shift_as_action]
  have hs : Power.Base (pure q (1 : X →L[ℝ] X)) (t • 1) := by
    intro f
    rw [Power.evaluate_pure,show Jet.constant ℂ n (f 1 • q) = f 1 • Jet.constant ℂ n q from
      LinearMap.map_smul_of_tower (Jet.constant ℂ n).toLinearMap (f 1) q,h,map_smul,smul_eq_mul]
    rw [Complex.real_smul,Complex.ofReal_mul,mul_comm]
  refine Power.summable hs ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => ?_) ((summable_geometric_of_lt_one (abs_nonneg _) ht).mul_right ‖(1 : X →L[ℝ] X)‖)
  rw [smul_pow,one_pow,norm_smul,norm_pow,Real.norm_eq_abs]

def graded (q : Jet ℂ n) (k : ℕ) (A : X →L[ℝ] X) :
    Values n X →L[ℝ] Values n X := (shift q ^ k).comp (diagonal n A)

theorem norm_diagonal (n : ℕ) (A : X →L[ℝ] X) : ‖diagonal n A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun i => ?_
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_le_pi_norm x i) (norm_nonneg _))

theorem fast_graded {A : ℕ → X →L[ℝ] X} (ha : fast A)
    (h : Jet.constant ℂ n q = (t:ℂ)) (ht : |t| < 1) :
    fast fun k => graded q (k+1) (A k) := by
  let T := (shift q : Values n X →L[ℝ] Values n X)
  have hs := bounded_power (X := X) h ht
  let B := ∑' j : ℕ, ‖T^j‖
  have hb : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  obtain ⟨r,hr,C,hc⟩ := ha
  refine ⟨r,hr,B*C,fun k => ?_⟩
  have he : ‖graded q (k+1) (A k)‖ ≤ B * ‖A k‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (hs.le_tsum (k+1) (fun _ _ => norm_nonneg _)) (norm_diagonal n _)
      (norm_nonneg _) hb)
  refine le_trans (mul_le_mul_of_nonneg_right he (pow_nonneg (zero_le_one.trans hr.le) _)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc k) hb

theorem graded_pure (q b : Jet ℂ n) (k : ℕ) (A : X →L[ℝ] X) (x : X) :
    graded q k A (pure b x) = pure (q^k*b) (A x) := by
  refine expand_ext fun f => ?_
  rw [graded,ContinuousLinearMap.comp_apply,Power.evaluate_pow]
  have he : diagonal n A (pure b x) = pure b (A x) := by
    funext i
    exact map_smul A _ _
  rw [he,Power.evaluate_pure,Power.evaluate_pure,mul_smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
