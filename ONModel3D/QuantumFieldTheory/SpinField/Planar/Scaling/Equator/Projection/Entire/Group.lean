module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Word
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Exponentiating a single real test on a common dense family

The Taylor vectors preserve the entire Gram matrix on the imaginary
axis. A dense isometry extension supplies a bounded operator on the
given physical space, and the reversed parameter gives its adjoint.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire

open Critical QFTInfra.WightmanAxiom Complex NonzeroQFT
open UniqueCFT.GNS.Spectrum.Wick (SameGram Total)
open scoped InnerProductSpace ComplexConjugate

variable {P : Set RealTest} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)}

structure System (J : JointField 2 E (Fin 2)) (P : Set RealTest) : Prop where
  regular : J.IsRegular
  adjoint : ∀ i, J.adjoint i = i
  total : Total (vector J (P := P))
  series : Series J P

namespace System

variable (S : System J P) (p : Letter P) (u v : List (Letter P))

include S in
theorem symmetric (x y : J.domain) :
    ⟪(field J p.1 p.2.val x).val, y.val⟫_ℂ = ⟪x.val, (field J p.1 p.2.val y).val⟫_ℂ := by
  have he : JointField.conjugate (JointField.complexify p.2.val) =
      JointField.complexify p.2.val := SchwartzMap.ext fun _ => Complex.conj_ofReal _
  unfold field
  rw [S.regular.adjoint, S.adjoint, he]

include S in
theorem slide (m n : ℕ) :
    ⟪iterate J p u (m+1), iterate J p v n⟫_ℂ =
      ⟪iterate J p u m, iterate J p v (n+1)⟫_ℂ := by
  simp only [iterate, vector, List.replicate_succ, List.cons_append, state_cons]
  exact S.symmetric p _ _

include S in
theorem slide_all (m : ℕ) :
    ⟪iterate J p u m, vector J v⟫_ℂ = ⟪vector J u, iterate J p v m⟫_ℂ := by
  suffices h : ∀ n, ⟪iterate J p u m, iterate J p v n⟫_ℂ =
      ⟪vector J u, iterate J p v (n+m)⟫_ℂ by simpa only [zero_add] using! h 0
  induction m with
  | zero => intro n; rfl
  | succ m ih =>
    intro n
    rw [S.slide p u v, ih, Nat.succ_add, Nat.add_succ]

variable [CompleteSpace E]

def solution (J : JointField 2 E (Fin 2)) (p : Letter P) (u : List (Letter P))
    (m : ℕ) (t : ℝ) :=
  insertionAnalyticVector (iterate J p u) m ((t : ℂ) * I)

omit [CompleteSpace E] in
theorem solution_zero (m : ℕ) : solution J p u m 0 = iterate J p u m := by
  simp [solution]

include S

theorem solution_derivative (t : ℝ) : HasDerivAt (solution J p u 0)
    (I • solution J p u 1 t) t := by
  have hline : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I t := by
    simpa only [ofRealCLM_apply, ofReal_one, one_mul] using
      (ofRealCLM.hasDerivAt (x := t)).mul_const I
  exact (insertionAnalyticVector_hasDerivAt (iterate J p u) 0
    (S.series.single p u 0) _).scomp t hline

theorem solution_shift (t : ℝ) :
    ⟪solution J p u 1 t, solution J p v 0 t⟫_ℂ =
      ⟪solution J p u 0 t, solution J p v 1 t⟫_ℂ := by
  let z := (t : ℂ) * I
  change (innerSLFlip ℂ (solution J p v 0 t)) (insertionAnalyticVector (iterate J p u) 1 z) =
    (innerSLFlip ℂ (solution J p v 1 t)) (insertionAnalyticVector (iterate J p u) 0 z)
  rw [insertionAnalyticVector, insertionAnalyticVector,
    ContinuousLinearMap.map_tsum _ (S.series.single p u 1 z).of_norm,
    ContinuousLinearMap.map_tsum _ (S.series.single p u 0 z).of_norm]
  apply tsum_congr
  intro m
  change (innerSL ℂ (coeff t m • iterate J p u (m+1))) (insertionAnalyticVector (iterate J p v) 0 z) =
    (innerSL ℂ (coeff t m • iterate J p u m)) (insertionAnalyticVector (iterate J p v) 1 z)
  rw [insertionAnalyticVector, insertionAnalyticVector,
    ContinuousLinearMap.map_tsum _ (S.series.single p v 0 z).of_norm,
    ContinuousLinearMap.map_tsum _ (S.series.single p v 1 z).of_norm]
  apply tsum_congr
  intro n
  simp only [innerSL_apply_apply, inner_smul_left, inner_smul_right, add_zero, S.slide]

theorem gram (t : ℝ) :
    SameGram (vector J) (fun w : List (Letter P) => solution J p w 0 t) := by
  intro x y
  let g := fun s => ⟪solution J p x 0 s, solution J p y 0 s⟫_ℂ
  have hd (s) : HasDerivAt g 0 s := by
    apply ((S.solution_derivative p x s).inner ℂ (S.solution_derivative p y s)).congr_deriv
    rw [inner_smul_right, inner_smul_left, S.solution_shift, conj_I, neg_mul]
    ring
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [g, solution_zero] using! h

def pulse (t : ℝ) : E →L[ℂ] E :=
  ((S.gram p t).isometry S.total).toContinuousLinearMap

theorem pulse_apply (t : ℝ) : S.pulse p t (vector J u) = solution J p u 0 t :=
  (S.gram p t).isometry_apply S.total u

theorem pulse_sum (t : ℝ) : HasSum (fun n => coeff t n • iterate J p u n)
    (S.pulse p t (vector J u)) := by
  rw [S.pulse_apply]
  exact (S.series.single p u 0 ((t : ℂ) * I)).of_norm.hasSum

theorem derivative : HasDerivAt (fun t => S.pulse p t (vector J u))
    (I • vector J (p :: u)) 0 := by
  simp only [S.pulse_apply]
  simpa only [solution_zero] using! S.solution_derivative p u 0

omit [CompleteSpace E] S in
theorem conj_coeff (t : ℝ) (n : ℕ) : conj (coeff t n) = coeff (-t) n := by
  simp only [coeff, map_div₀, map_pow, map_natCast, map_mul, conj_I, conj_ofReal,
    ofReal_neg, neg_mul, mul_neg]

theorem pulse_star (t : ℝ) : star (S.pulse p t) = S.pulse p (-t) := by
  refine ContinuousLinearMap.ext_on S.total ?_
  rintro _ ⟨x, rfl⟩
  suffices he : innerSL ℂ (star (S.pulse p t) (vector J x)) =
      innerSL ℂ (S.pulse p (-t) (vector J x)) from
    ext_inner_right ℂ fun y => DFunLike.congr_fun he y
  refine ContinuousLinearMap.ext_on S.total ?_
  rintro _ ⟨y,rfl⟩
  rw [innerSL_apply_apply, innerSL_apply_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h₁ := (S.pulse_sum p y t).mapL (innerSL ℂ (vector J x))
  have h₂ := (S.pulse_sum p x (-t)).mapL (innerSLFlip ℂ (vector J y))
  refine h₁.unique ?_
  refine h₂.congr_fun fun n => ?_
  symm
  change ⟪coeff (-t) n • iterate J p x n, vector J y⟫_ℂ =
    ⟪vector J x, coeff t n • iterate J p y n⟫_ℂ
  rw [inner_smul_left, inner_smul_right, conj_coeff, neg_neg, S.slide_all]

end System
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire
end
