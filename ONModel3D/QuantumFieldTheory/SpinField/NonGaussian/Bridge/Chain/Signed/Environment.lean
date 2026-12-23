module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Mark

/-! A graph with prescribed initial radii is the same as the graph with weakened couplings and unit radii. Each ordinary leg keeps the square root of its initial radius as an exterior factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory Set Sector
open StatisticalMechanics.PhaseDiagram XY Current
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E) {Q r : I → ℝ}

/-- Absorb the initial squared radii Q in the couplings. -/
def environment (g : Graph I E) (Q : I → ℝ) : Graph I E where
  left := g.left
  right := g.right
  coupling := g.weaken Q
  nonneg := g.weaken_nonneg Q

omit [Fintype I] [Fintype E] in
theorem environment_weaken (hQ : 0 ≤ Q) :
    (environment g Q).weaken r = g.weaken (Q*r) := by
  funext e
  simp only [Graph.weaken,environment,Pi.mul_apply,Real.sqrt_mul (hQ _)]
  ring

theorem environment_vacuum (hQ : 0 ≤ Q) :
    vacuum (environment g Q) r = vacuum g (Q*r) := by
  rw [vacuum,vacuum,environment_weaken g hQ]
  rfl

theorem environment_residual (hQ : 0 ≤ Q) (p n : I → ℕ) :
    residual g (Q*r) p n = ratePower (Real.sqrt ∘ Q) (p+n) *
      residual (environment g Q) r p n := by
  have hs (k : I → ℕ) : ratePower (Real.sqrt ∘ (Q*r)) k =
      ratePower (Real.sqrt ∘ Q) k * ratePower (Real.sqrt ∘ r) k := by
    simp only [ratePower,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [← mul_pow,Function.comp_apply,Pi.mul_apply,Real.sqrt_mul (hQ i)]
      rfl
  rw [residual_eq,residual_eq,environment_weaken g hQ,hs,hs,ratePower_add]
  change _ = _ * (_ * fourier g.charge _ _)
  ring

variable [DecidableEq I] {F : Reading I}

omit [Fintype I] in
theorem environment_jump (i j : I) :
    (environment g Q).jump i j = Real.sqrt (Q i) * Real.sqrt (Q j) * g.jump i j := by
  rw [Prediction.jump_sum,Prediction.jump_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (if g.left e = i ∧ g.right e = j then g.weaken Q e / 2 else 0) +
    (if g.right e = i ∧ g.left e = j then g.weaken Q e / 2 else 0) = _
  rw [mul_add]
  congr 1
  · split
    · next h => rw [Graph.weaken,h.1,h.2]; ring
    · rw [mul_zero]
  · split
    · next h => rw [Graph.weaken,h.1,h.2]; ring
    · rw [mul_zero]

omit [Fintype I] in
theorem primitive_scale (hQ : 0 ≤ Q) (a : I) (F : Reading I) (r : I → ℝ) :
    primitive a F (Q*r) = ENNReal.ofReal (Q a) * primitive a (fun s => F (Q*s)) r := by
  rcases (hQ a).eq_or_lt with h|h
  · simp [primitive,Pi.mul_apply,show Q a = 0 from h.symm]
  change 0 < Q a at h
  have hi : (fun s : ℝ => Q a * s) '' Ioo 0 (r a) = Ioo 0 (Q a * r a) := by
    rw [image_mul_left_Ioo h,mul_zero]
  rw [primitive,Pi.mul_apply,← hi,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun _ => Q a) (fun s _ => by simpa using ((hasDerivAt_id s).const_mul (Q a)).hasDerivWithinAt)
    (mul_right_injective₀ h.ne').injOn,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,abs_of_pos h]
  refine congrArg (_ * ·) (lintegral_congr fun s => congrArg F ?_)
  funext i
  by_cases hi : i = a
  · subst i; simp
  · simp [hi]

omit [Fintype I] in
theorem integrate_scale (hQ : 0 ≤ Q) (w : List I) (F : Reading I) (r : I → ℝ) :
    integrate w F (Q*r) = (w.map fun i => ENNReal.ofReal (Q i)).prod *
      integrate w (fun s => F (Q*s)) r := by
  induction w generalizing r with
  | nil => simp [integrate]
  | cons a w ih =>
    rw [integrate,primitive_scale hQ,List.map_cons,List.prod_cons,mul_assoc]
    refine congrArg (_ * ·) ?_
    simp only [ih,integrate,primitive]
    have ht : (w.map fun i => ENNReal.ofReal (Q i)).prod ≠ ⊤ := by
      clear ih
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [List.map_cons,List.prod_cons]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ih
    exact lintegral_const_mul' _ _ ht

omit [Fintype I] in
theorem rate_scale (hQ : 0 ≤ Q) (a : I) (w : List I) :
    rate g a w * ((a :: w).map fun i => ENNReal.ofReal (Q i)).prod =
      ENNReal.ofReal (Real.sqrt (Q a) * Real.sqrt (Q (finish a w))) *
        rate (environment g Q) a w := by
  induction w generalizing a with
  | nil => simp [rate,Real.mul_self_sqrt (hQ a)]
  | cons i w ih =>
    have hs (j : I) := Real.sqrt_nonneg (Q j)
    rw [rate,List.map_cons,List.prod_cons,finish_cons,rate,environment_jump,mul_mul_mul_comm,ih,
      ← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (g.jump_nonneg a i),
      ← ENNReal.ofReal_mul (mul_nonneg (g.jump_nonneg a i) (hQ a)),
      ← ENNReal.ofReal_mul (mul_nonneg (hs _) (hs _))]
    congr 2
    nth_rw 1 [← Real.mul_self_sqrt (hQ a)]
    ring

omit [Fintype I] in
/-- A path at initial radii Q is a path of the weakened graph at unit scale. -/
theorem environment_act (hQ : 0 ≤ Q) (a b : I) (F : Reading I) (r : I → ℝ) :
    act (bare g a b) F (Q*r) = ENNReal.ofReal (Real.sqrt (Q a) * Real.sqrt (Q b)) *
      act (bare (environment g Q) a b) (fun s => F (Q*s)) r := by
  rw [act,act,← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  cases w with
  | nil => simp [bare]
  | cons i w =>
    rw [integrate_scale hQ,bare,bare]
    split
    · next h =>
      rw [← mul_assoc,rate_scale g hQ,h.2,h.1,mul_assoc]
    · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end
