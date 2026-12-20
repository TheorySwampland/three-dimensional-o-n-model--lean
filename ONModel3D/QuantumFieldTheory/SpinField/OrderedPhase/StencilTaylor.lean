module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Uniform second-order Taylor approximation of the positive central
difference. The third Schwartz seminorm bounds the remainders in both
directions at every lattice site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open QFTInfra.Foundation
open Critical (RealTest)
open scoped LineDeriv

private theorem second_order_remainder {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    {C : ℝ} (hC : ∀ t, |iteratedDeriv 3 g t| ≤ C) {t : ℝ} (ht : t ≠ 0) :
    |g t - (g 0 + t * deriv g 0 + t^2 / 2 * iteratedDeriv 2 g 0)| ≤ C * |t|^3 / 6 := by
  have hdiff (n : ℕ) (hn : n ≤ 3) :
      iteratedDerivWithin n g (Set.uIcc 0 t) 0 = iteratedDeriv n g 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht.symm)
      (hg.of_le (by exact_mod_cast hn)).contDiffAt Set.left_mem_uIcc
  have hp : taylorWithinEval g 2 (Set.uIcc 0 t) 0 t =
      g 0 + t * deriv g 0 + t^2 / 2 * iteratedDeriv 2 g 0 := by
    rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,
      hdiff 1 (by decide),hdiff 2 (by decide),iteratedDeriv_one]
    norm_num only [Nat.factorial,sub_zero,smul_eq_mul]
    ring
  obtain ⟨s,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) ht.symm hg.contDiffOn
  rw [← hp,he,abs_div,abs_mul,abs_pow]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hC s) (by positivity))
    (by norm_num)

private def along (f : RealTest) (y v : Point 2) (t : ℝ) : ℝ := f (y + t • v)

private theorem deriv_along (f : RealTest) (y v : Point 2) :
    deriv (along f y v) = along (∂_{v} f) y v := by
  funext t
  have ht : HasDerivAt (fun s : ℝ => y + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  exact ((f.hasFDerivAt _).comp_hasDerivAt t ht).deriv

private theorem iteratedDeriv_along (f : RealTest) (y v : Point 2) (n : ℕ) :
    iteratedDeriv n (along f y v) = along (∂^{fun _ : Fin n => v} f) y v := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih => rw [iteratedDeriv_succ,ih,deriv_along]; rfl

private theorem third_along_le (f : RealTest) (y v : Point 2) (hv : ‖v‖ = 1) (t : ℝ) :
    |iteratedDeriv 3 (along f y v) t| ≤ SchwartzMap.seminorm ℝ 0 3 f := by
  rw [iteratedDeriv_along,along,SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,
    ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simpa only [hv,Finset.prod_const_one,mul_one] using
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 3 (y + t • v)

theorem exists_stencil_taylor_bound (f : RealTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Point 2) (h : ℝ), 0 < h → ∀ i : Fin 3,
      let v := (Pi.single i 1 : Point 2)
      |((f y - f (y + h • v)) + (f y - f (y - h • v))) +
        h^2 * fderiv ℝ (fun x => fderiv ℝ f x v) y v| ≤ C * h^3 := by
  refine ⟨SchwartzMap.seminorm ℝ 0 3 f / 3,div_nonneg (apply_nonneg _ _) (by norm_num),?_⟩
  intro y h hh i v
  have hv : ‖v‖ = 1 := by rw [show v = Pi.single i 1 from rfl,Pi.norm_single,norm_one]
  have hg : ContDiff ℝ 3 (along f y v) :=
    (f.smooth 3).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hp := second_order_remainder hg (third_along_le f y v hv) hh.ne'
  have hm := second_order_remainder hg (third_along_le f y v hv) (neg_ne_zero.mpr hh.ne')
  have he : iteratedDeriv 2 (along f y v) 0 = fderiv ℝ (fun x => fderiv ℝ f x v) y v := by
    rw [iteratedDeriv_along,along,zero_smul,add_zero]
    rfl
  rw [he,abs_of_pos hh] at hp
  rw [he,abs_neg,abs_of_pos hh] at hm
  simp only [along,zero_smul,add_zero,neg_smul,← sub_eq_add_neg] at hp hm
  rw [abs_le] at hp hm ⊢
  constructor <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
