module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Boost
public import ONModel3D.StatisticalMechanics.LeeYang.Profile
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Ring

/-! Hyperbolic rotations commute with every wave operation whose spatial
part contains the second axis with weight one. The invariance of the
values extends from real to complex angles by uniqueness of analytic
functions, longitudinal-zero/balance.md, lines 27–39. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MvPolynomial LeeYang Filter
open scoped Topology

variable {I : Type*} [Fintype I] {N : ℕ+} {a j : Fin N} {f : I → ℝ} {c : Fin N → ℝ}

omit [Fintype I] in
theorem turn_beam_first (haj : a ≠ j) (f : I → ℝ) (s t : ℝ) :
    turn a j s t (beam f a) = s • beam f a + t • beam f j := by
  funext k
  rcases k with _ | ⟨i,k⟩
  · simp [turn]
  · by_cases ha : k = a
    · subst k
      simp [turn, beam_some, haj, haj.symm]
    · by_cases hj : k = j
      · subst k
        simp [turn, beam_some, haj.symm]
      · simp [turn, beam_some, ha, hj]

omit [Fintype I] in
theorem turn_beam_second (haj : a ≠ j) (f : I → ℝ) (s t : ℝ) :
    turn a j s t (beam f j) = t • beam f a + s • beam f j := by
  funext k
  rcases k with _ | ⟨i,k⟩
  · simp [turn]
  · by_cases ha : k = a
    · subst k
      simp [turn, beam_some, haj]
    · by_cases hj : k = j
      · subst k
        simp [turn, beam_some, haj, haj.symm]
      · simp [turn, beam_some, ha, hj]

omit [Fintype I] in
theorem turn_beam_other (f : I → ℝ) (s t : ℝ) {k : Fin N} (ha : k ≠ a) (hj : k ≠ j) :
    turn a j s t (beam f k) = beam f k := by
  funext l
  rcases l with _ | ⟨i,l⟩
  · simp [turn]
  · by_cases hl : l = a
    · subst l
      simp [turn, beam_some, ha.symm, hj.symm]
    · by_cases hl' : l = j
      · subst l
        simp [turn, beam_some, ha.symm, hj.symm, hl]
      · simp [turn, hl, hl']

theorem Invariant.wave {P : MvPolynomial (Axis I N) ℝ} (hP : Invariant a j P) (haj : a ≠ j)
    (hc : c j = 1) : Invariant a j (LeeYang.wave (beam f a) (spatial a f c) 0 P) := by
  intro s x
  let A := Real.cosh s
  let B := Real.sinh s
  have h2 (e y : Axis I N → ℝ) :
      eval (turn a j A B y) (dir (turn a j A B e) (dir (turn a j A B e) P)) =
        eval y (dir e (dir e P)) := by
    exact eval_dir_turn (fun z => eval_dir_turn (hP s) e z) e y
  have hj : j ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨haj.symm, Finset.mem_univ _⟩
  have ha : spatial a f c a = 0 := by simp [spatial]
  have hj' : spatial a f c j = beam f j := by simp [spatial, haj.symm, hc]
  have hs (y : Axis I N → ℝ) : (∑ k, eval y (dir (spatial a f c k) (dir (spatial a f c k) P))) =
      (∑ k ∈ (Finset.univ.erase a).erase j,
        eval y (dir (spatial a f c k) (dir (spatial a f c k) P))) +
          eval y (dir (beam f j) (dir (beam f j) P)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), ← Finset.sum_erase_add _ _ hj, ha, hj']
    simp [dir]
  have hk : (∑ k ∈ (Finset.univ.erase a).erase j,
      eval (turn a j A B x) (dir (spatial a f c k) (dir (spatial a f c k) P))) =
        ∑ k ∈ (Finset.univ.erase a).erase j,
          eval x (dir (spatial a f c k) (dir (spatial a f c k) P)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := Finset.mem_erase.mp hk
    have hka := (Finset.mem_erase.mp h.2).1
    have he : turn a j A B (spatial a f c k) = spatial a f c k := by
      rw [spatial, ite_eq_right hka, turn_smul, turn_beam_other f A B hka h.1]
    simpa only [he] using h2 (spatial a f c k) x
  have h1 := h2 (beam f a) x
  have h3 := h2 (beam f j) x
  rw [turn_beam_first haj] at h1
  rw [turn_beam_second haj] at h3
  simp only [dir_vector_add, dir_vector_smul, dir_add, dir_C_mul, map_add, map_mul, eval_C]
    at h1 h3
  simp only [LeeYang.wave, add_zero, map_one, one_mul, map_sub, map_sum, hs]
  change eval (turn a j A B x) _ - (_ + eval (turn a j A B x) _) = _
  rw [hk]
  have hh : A^2 - B^2 = 1 := Real.cosh_sq_sub_sinh_sq s
  linear_combination h1 - h3 - (eval (turn a j A B x) (dir (beam f a) (dir (beam f a) P)) -
    eval (turn a j A B x) (dir (beam f j) (dir (beam f j) P))) * hh

theorem Invariant.evolve {P : MvPolynomial (Axis I N) ℝ} (hP : Invariant a j P) (haj : a ≠ j)
    (hc : c j = 1) (d : ℕ) (τ : ℝ) :
    Invariant a j (LeeYang.evolve d none (beam f a) (spatial a f c) 0 τ P) := by
  have hi (n : ℕ) : Invariant a j ((step none (beam f a) (spatial a f c) 0)^[n] P) := by
    induction n with
    | zero => exact hP
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro s x
      have h := (((invariant_aux I a j).pow 2).mul (ih.wave (f := f) haj hc)) s x
      simp only [step, neg_mul, map_neg]
      exact congrArg Neg.neg h
  exact .sum _ fun n _ => (Invariant.C _).mul (hi n)

/-- The linear forms substituted for the coordinates. -/
def forms (a j : Fin N) (s t : ℝ) : Axis I N → MvPolynomial (Axis I N) ℝ :=
  turn a j (MvPolynomial.C s) (MvPolynomial.C t) X

omit [Fintype I] in
theorem eval₂_forms {R : Type*} [CommRing R] (φ : ℝ →+* R) (s t : ℝ) (z : Axis I N → R)
    (k : Axis I N) : eval₂ φ z (forms a j s t k) = turn a j (φ s) (φ t) z k := by
  rcases k with _ | ⟨i,k⟩
  · simp [forms, turn]
  · simp only [forms, turn]
    split_ifs <;> simp

omit [Fintype I] in
theorem eval₂_substitute {R : Type*} [CommRing R] (φ : ℝ →+* R) (s t : ℝ) (z : Axis I N → R)
    (P : MvPolynomial (Axis I N) ℝ) :
    eval₂ φ z (aeval (forms a j s t) P) = eval₂ φ (turn a j (φ s) (φ t) z) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => rw [map_add, eval₂_add, hP, hQ, eval₂_add]
  | mul_X P k hP => rw [map_mul, eval₂_mul, hP, eval₂_mul, aeval_X, eval₂_forms, eval₂_X]

omit [Fintype I] in
theorem Invariant.substitute {P : MvPolynomial (Axis I N) ℝ} (hP : Invariant a j P) (s : ℝ) :
    aeval (forms a j (Real.cosh s) (Real.sinh s)) P = P := by
  apply MvPolynomial.funext
  intro x
  exact (eval₂_substitute (RingHom.id ℝ) _ _ x P).trans (hP s x)

omit [Fintype I] in
/-- The invariance at complex angles and complex points. -/
theorem Invariant.complex {P : MvPolynomial (Axis I N) ℝ} (hP : Invariant a j P)
    (s : ℂ) (z : Axis I N → ℂ) :
    eval₂ Complex.ofRealHom (turn a j (Complex.cosh s) (Complex.sinh s) z) P =
      eval₂ Complex.ofRealHom z P := by
  let g (s : ℂ) := eval₂ Complex.ofRealHom (turn a j (Complex.cosh s) (Complex.sinh s) z) P
  have hg : Differentiable ℂ g := by
    have hk (k : Axis I N) :
        Differentiable ℂ (fun s => turn a j (Complex.cosh s) (Complex.sinh s) z k) := by
      rcases k with _ | ⟨i,k⟩
      · exact differentiable_const _
      · simp only [turn]
        split_ifs
        · exact (Complex.differentiable_cosh.mul_const _).add
            (Complex.differentiable_sinh.mul_const _)
        · exact (Complex.differentiable_sinh.mul_const _).add
            (Complex.differentiable_cosh.mul_const _)
        · exact differentiable_const _
    unfold g
    clear hP
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add P Q hP hQ => simpa only [eval₂_add] using hP.fun_add hQ
    | mul_X P k hP => simpa only [eval₂_mul, eval₂_X] using hP.fun_mul (hk k)
  have hr (r : ℝ) : g r = eval₂ Complex.ofRealHom z P := by
    have h := eval₂_substitute (a := a) (j := j) Complex.ofRealHom (Real.cosh r) (Real.sinh r) z P
    rw [hP.substitute r] at h
    simpa only [g, Complex.ofRealHom_eq_coe, Complex.ofReal_cosh, Complex.ofReal_sinh] using h.symm
  have ha : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  have hf : ∃ᶠ w in 𝓝[≠] (0:ℂ), g w = eval₂ Complex.ofRealHom z P := by
    have ht : Tendsto (fun n : ℕ => ((1/((n:ℝ)+1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h := (Complex.continuous_ofReal.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [Complex.ofReal_zero] at h
      · exact Complex.ofReal_ne_zero.mpr (by positivity)
    exact ht.frequently (Frequently.of_forall fun n => hr _)
  exact ha.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const isPreconnected_univ
    (Set.mem_univ 0) hf (Set.mem_univ s)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
