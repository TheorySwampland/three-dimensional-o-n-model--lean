module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Field

/-! One label of a real colour is joined to the other labels of this colour, for every
polynomial in all colours and at all squared radii. This is the integration by parts on
the spheres in terms of the times of one bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set
open scoped NNReal
open QuantumFieldTheory.SpinField.Critical.Charge (Residual)
open Duration.Cut Graph.Bridge
open MvPolynomial (X C pderiv)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j a b : Fin N} {u v : E → I} {J : E → ℝ}
  {q : I → ℝ}

/-- The mean of a polynomial at the squared radii `q`, times the vacuum. -/
def full (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N) (F : Field I N) (q : I → ℝ) :
    ℂ := ((vacancy (graph u v J hJ) i j q).toReal : ℂ) * mom u v J F q

theorem full_product (h : i ≠ j) (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (f : Duration.Cut.Poly I)
    (m : I × Residual a b → ℕ) (q : I → ℝ) :
    full u v hJ i j (embed I a b f * cross a b m) q =
      (bulk u v hJ a b (crossing a b m) f q : ℂ) := by
  rw [full, mom_product hab, bulk, vacancy_plane _ h hab, Complex.ofReal_mul]

omit [Fintype I] in
theorem continuous_eval (F : Field I N) :
    Continuous fun p : (I → ℝ) × (I → Spin N) => MvPolynomial.eval (spot p.1 p.2) F := by
  have hs (p : I × Fin N) : Continuous fun z : (I → ℝ) × (I → Spin N) => spot z.1 z.2 p :=
    Complex.continuous_ofReal.comp (((continuous_apply p.1).comp continuous_fst).sqrt.mul
      ((EuclideanSpace.proj p.2).continuous.comp (continuous_subtypeVal.comp
        ((continuous_apply p.1).comp continuous_snd))))
  exact F.continuous_eval.comp (continuous_pi hs)

omit [Fintype I] in
theorem continuous_mean (F : Field I N) (q : I → ℝ) :
    Continuous fun σ : I → Spin N => MvPolynomial.eval (spot q σ) F :=
  have hs (p : I × Fin N) : Continuous fun σ : I → Spin N => spot q σ p :=
    Complex.continuous_ofReal.comp (continuous_const.mul
      ((EuclideanSpace.proj p.2).continuous.comp (continuous_subtypeVal.comp
        (continuous_apply p.1))))
  F.continuous_eval.comp (continuous_pi hs)

theorem full_add (hJ : ∀ e, 0 ≤ J e) (F H : Field I N) (q : I → ℝ) :
    full u v hJ i j (F + H) q = full u v hJ i j F q + full u v hJ i j H q := by
  have hs := Graph.Source.average_sum (u := u) (v := v) (J := dim u v J q) (Finset.univ : Finset Bool)
    (F := fun c σ => MvPolynomial.eval (spot q σ) (if c then F else H))
    fun c _ => continuous_mean _ q
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at hs
  simp only [full, mom, map_add, hs, mul_add]

theorem full_smul (hJ : ∀ e, 0 ≤ J e) (c : ℂ) (F : Field I N) (q : I → ℝ) :
    full u v hJ i j (C c * F) q = c * full u v hJ i j F q := by
  simp only [full, mom, map_mul, MvPolynomial.eval_C, Graph.Source.average_const_mul]
  ring

theorem full_sum {A : Type*} (hJ : ∀ e, 0 ≤ J e) (S : Finset A) (F : A → Field I N) (q : I → ℝ) :
    full u v hJ i j (∑ c ∈ S, F c) q = ∑ c ∈ S, full u v hJ i j (F c) q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := full_smul (i := i) (j := j) (u := u) (v := v) hJ 0 (0 : Field I N) q
    simpa using h
  | insert c S hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, full_add, ih]

omit [Fintype E] in
/-- The products of planar polynomials and transverse monomials span. -/
theorem span_products (hab : a ≠ b) (F : Field I N) :
    F ∈ Submodule.span ℂ (range fun p : Duration.Cut.Poly I × (I × Residual a b → ℕ) =>
      embed I a b p.1 * cross a b p.2) := by
  classical
  set S := Submodule.span ℂ (range fun p : Duration.Cut.Poly I × (I × Residual a b → ℕ) =>
      embed I a b p.1 * cross a b p.2)
  have hm (f : Duration.Cut.Poly I) (m : I × Residual a b → ℕ) : embed I a b f * cross a b m ∈ S :=
    Submodule.subset_span ⟨(f, m), rfl⟩
  have hl (x : I) : embed I a b (X (Sum.inl x)) = X (x, a) + C Complex.I * X (x, b) := by simp [embed]
  have hr (x : I) : embed I a b (X (Sum.inr x)) = X (x, a) - C Complex.I * X (x, b) := by simp [embed]
  induction F using MvPolynomial.induction_on with
  | C c =>
    have h := S.smul_mem c (hm 1 0)
    simpa [cross, MvPolynomial.smul_eq_C_mul] using h
  | add F H hF hH => exact S.add_mem hF hH
  | mul_X F p hF =>
    obtain ⟨x, c⟩ := p
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨⟨f, m⟩, rfl⟩ := hF
      have h1 := hm (f * X (Sum.inl x)) m
      have h2 := hm (f * X (Sum.inr x)) m
      rw [map_mul, hl] at h1
      rw [map_mul, hr] at h2
      by_cases ha : c = a
      · subst ha
        have h := S.smul_mem (1 / 2 : ℂ) (S.add_mem h1 h2)
        convert h using 1
        have h3 : (C (1 / 2 : ℂ) : Field I N) * 2 = 1 := by
          rw [show (2 : Field I N) = C 2 from rfl, ← map_mul]
          norm_num
        rw [MvPolynomial.smul_eq_C_mul]
        linear_combination (-(embed I c b f * cross c b m * X (x, c))) * h3
      · by_cases hb : c = b
        · subst hb
          have h := S.smul_mem (-Complex.I / 2 : ℂ) (S.sub_mem h1 h2)
          convert h using 1
          have h3 : (C (-Complex.I / 2 : ℂ) : Field I N) * (2 * C Complex.I) = 1 := by
            rw [show (2 : Field I N) = C 2 from rfl, ← map_mul, ← map_mul]
            have : -Complex.I / 2 * (2 * Complex.I) = 1 := by
              linear_combination -Complex.I_mul_I
            rw [this, map_one]
          rw [MvPolynomial.smul_eq_C_mul]
          linear_combination (-(embed I a c f * cross a c m * X (x, c))) * h3
        · have h := hm f (m + Pi.single (x, ⟨c, ha, hb⟩) 1)
          convert h using 1
          have hc : cross a b (m + Pi.single (x, ⟨c, ha, hb⟩) 1) = cross a b m * X (x, c) := by
            simp only [cross, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
            refine congrArg _ ?_
            rw [Finset.prod_eq_single_of_mem (x, ⟨c, ha, hb⟩) (Finset.mem_univ _) fun p _ hp => by
              rw [Pi.single_eq_of_ne hp, pow_zero], Pi.single_eq_same, pow_one]
          rw [hc, mul_assoc]
    | zero => rw [zero_mul]; exact S.zero_mem
    | add F H _ _ hF hH => rw [add_mul]; exact S.add_mem hF hH
    | smul c F _ hF => rw [smul_mul_assoc]; exact S.smul_mem c hF

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
