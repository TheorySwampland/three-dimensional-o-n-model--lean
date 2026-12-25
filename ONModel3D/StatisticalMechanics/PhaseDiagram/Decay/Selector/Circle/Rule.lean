module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Pull

/-! The rule for one label of a real colour in the presence of any polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set
open scoped NNReal
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (Residual)
open Duration.Cut Graph.Bridge
open MvPolynomial (X C pderiv)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j a b : Fin N} {u v : E → I} {J : E → ℝ}
  {q : I → ℝ}

theorem continuous_mom (F : Field I N) : Continuous (mom u v J F) := by
  have he : Continuous fun p : (I → ℝ) × (I → Spin N) =>
      (Real.exp (exchange u v (dim u v J p.1) p.2) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_dimmed N u v J).rexp
  have h := continuous_parametric_integral_of_continuous (μ := LeeYang.prior I N)
    (f := fun q σ => MvPolynomial.eval (spot q σ) F *
      (Real.exp (exchange u v (dim u v J q) σ) : ℂ)) ((continuous_eval F).mul he) isCompact_univ
  simp only [Measure.restrict_univ] at h
  refine h.div (Complex.continuous_ofReal.comp (continuous_average
    (continuous_dimmed N u v J).rexp)) fun q => ?_
  exact Complex.ofReal_ne_zero.mpr (LeeYang.partition_pos
    (continuous_exchange (u := u) (v := v) (J := dim u v J q) N)).ne'

theorem measurable_full (hJ : ∀ e, 0 ≤ J e) (F : Field I N) : Measurable (full u v hJ i j F) :=
  (Complex.measurable_ofReal.comp (measurable_vacancy _ i j).ennreal_toReal).mul
    (continuous_mom F).measurable

theorem level_unit (u v : E → I) (J : E → ℝ) (a b : Fin N) (q : I → ℝ) :
    level u v J a b (fun _ => 1) 1 q = 1 := by
  have h : (fun σ : I → Spin N => (planar (plane a b q σ) 1).re * (1 : ℝ)) = fun _ => 1 := by
    funext σ
    rw [map_one, Complex.one_re, mul_one]
  rw [level, h, LayerBridge.Capacity.mean_const
    (continuous_exchange (u := u) (v := v) (J := dim u v J q) N)]

variable [DecidableEq I]

/-- The mean of any polynomial at the remaining radii is integrable over the times. -/
theorem integrable_left (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1)
    (x y : I) (F : Field I N) :
    Integrable (left q (full u v hJ i j F)) (link u v hJ x y) := by
  have h1 := (join_left (u := u) (v := v) h hJ hq hQ (G := fun _ => 1) continuous_const x
    (X (Sum.inr y))).1 y
  rw [MvPolynomial.pderiv_X_self] at h1
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_mom (u := u) (v := v) (J := J) F).continuousOn
  refine (h1.const_mul K).mono' (measurable_left (measurable_full hJ F) q).aestronglyMeasurable ?_
  filter_upwards [raw_nonneg (graph u v J hJ) (Pi.single x 1) (Pi.single y 1)] with T hT
  by_cases hb : T ∈ below q
  · have hs : q - T ∈ Icc (0 : I → ℝ) 1 :=
      ⟨fun x => (left_pos hb x).le, (sub_le_self _ hT).trans hQ⟩
    simp only [left, indicator_of_mem hb]
    rw [full, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, bulk,
      level_unit, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK _ hs) ENNReal.toReal_nonneg
  · simp only [left, indicator_of_notMem hb, norm_zero, mul_zero, le_refl]

omit [Fintype I] in
theorem pderiv_embed (hab : a ≠ b) (y : I) (f : Duration.Cut.Poly I) :
    pderiv (y, a) (embed I a b f) =
      embed I a b (pderiv (Sum.inl y) f) + embed I a b (pderiv (Sum.inr y) f) := by
  have hb (x : I) : pderiv (y, a) (X (x, b) : Field I N) = 0 :=
    MvPolynomial.pderiv_X_of_ne fun he => hab (congrArg Prod.snd he).symm
  have ha (x : I) : pderiv (y, a) (X (x, a) : Field I N) = if x = y then 1 else 0 := by
    split
    · rename_i hx
      rw [hx, MvPolynomial.pderiv_X_self]
    · rename_i hx
      exact MvPolynomial.pderiv_X_of_ne fun he => hx (congrArg Prod.fst he)
  have hi (x : I) (s : I ⊕ I) : pderiv s (X (Sum.inl x) : Duration.Cut.Poly I) =
      if Sum.inl x = s then 1 else 0 := by
    split
    · rename_i hx
      rw [← hx, MvPolynomial.pderiv_X_self]
    · rename_i hx
      exact MvPolynomial.pderiv_X_of_ne hx
  have hr (x : I) (s : I ⊕ I) : pderiv s (X (Sum.inr x) : Duration.Cut.Poly I) =
      if Sum.inr x = s then 1 else 0 := by
    split
    · rename_i hx
      rw [← hx, MvPolynomial.pderiv_X_self]
    · rename_i hx
      exact MvPolynomial.pderiv_X_of_ne hx
  induction f using MvPolynomial.induction_on with
  | C c => simp [embed]
  | add f h hf hh => simp only [map_add, hf, hh]; ring
  | mul_X f x hf =>
    rcases x with x | x
    · have he : embed I a b (X (Sum.inl x)) = X (x, a) + C Complex.I * X (x, b) := by simp [embed]
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hf, he, ha, hb, hi,
        MvPolynomial.pderiv_C, Sum.inl.injEq, reduceCtorEq, ite_false, mul_zero, zero_add,
        add_zero]
      split_ifs <;> simp only [map_one, map_zero, mul_one, mul_zero] <;> ring
    · have he : embed I a b (X (Sum.inr x)) = X (x, a) - C Complex.I * X (x, b) := by simp [embed]
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, map_sub, hf, he, ha, hb, hr,
        MvPolynomial.pderiv_C, Sum.inr.injEq, reduceCtorEq, ite_false, mul_zero, zero_add,
        add_zero, sub_zero]
      split_ifs <;> simp only [map_one, map_zero, mul_one, mul_zero] <;> ring

theorem pderiv_cross (y : I) (m : I × Residual a b → ℕ) :
    pderiv (y, a) (cross a b m : Field I N) = 0 := by
  unfold cross
  induction (Finset.univ : Finset (I × Residual a b)) using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Derivation.leibniz, ih, Derivation.leibniz_pow,
      MvPolynomial.pderiv_X_of_ne fun he => p.2.property.1 (congrArg Prod.snd he)]
    simp

/-- One label of the colour `a` is joined to one of the other labels of this colour. -/
theorem pull_label (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1) (a : Fin N)
    (x : I) (F : Field I N) :
    full u v hJ i j (X (x, a) * F) q =
      1 / 2 * ∑ y, ∫ T, left q (full u v hJ i j (pderiv (y, a) F)) T ∂link u v hJ x y := by
  obtain ⟨b, hab⟩ : ∃ b : Fin N, a ≠ b := by
    by_cases ha : a = i
    · exact ⟨j, ha ▸ h⟩
    · exact ⟨i, ha⟩
  have hadd (F H : Field I N) : left q (full u v hJ i j (F + H)) =
      fun T => left q (full u v hJ i j F) T + left q (full u v hJ i j H) T := by
    funext T
    by_cases hT : T ∈ below q
    · simp only [left, indicator_of_mem hT, full_add]
    · simp only [left, indicator_of_notMem hT, add_zero]
  have hsmul (c : ℂ) (F : Field I N) : left q (full u v hJ i j (C c * F)) =
      fun T => c * left q (full u v hJ i j F) T := by
    funext T
    by_cases hT : T ∈ below q
    · simp only [left, indicator_of_mem hT, full_smul]
    · simp only [left, indicator_of_notMem hT, mul_zero]
  induction span_products hab F using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨⟨f, m⟩, rfl⟩ := hF
    have hx : X (x, a) * (embed I a b f * cross a b m) = C (1 / 2 : ℂ) *
        (embed I a b (X (Sum.inl x) * f) * cross a b m +
          embed I a b (X (Sum.inr x) * f) * cross a b m) := by
      have h3 : (C (1 / 2 : ℂ) : Field I N) * 2 = 1 := by
        rw [show (2 : Field I N) = C 2 from rfl, ← map_mul]
        norm_num
      have h1 : embed I a b (X (Sum.inl x)) = X (x, a) + C Complex.I * X (x, b) := by simp [embed]
      have h2 : embed I a b (X (Sum.inr x)) = X (x, a) - C Complex.I * X (x, b) := by simp [embed]
      rw [map_mul, map_mul, h1, h2]
      linear_combination (-(X (x, a) * embed I a b f * cross a b m)) * h3
    have hd (y : I) : pderiv (y, a) (embed I a b f * cross a b m) =
        embed I a b (pderiv (Sum.inl y) f) * cross a b m +
          embed I a b (pderiv (Sum.inr y) f) * cross a b m := by
      rw [Derivation.leibniz, pderiv_cross, pderiv_embed hab, smul_zero, zero_add, smul_eq_mul]
      ring
    have hl := join_left (u := u) (v := v) hab hJ hq hQ (continuous_crossing m) x f
    have hr := join_right (u := u) (v := v) hab hJ hq hQ (continuous_crossing m) x f
    have hc (f : Duration.Cut.Poly I) : left q (full u v hJ i j (embed I a b f * cross a b m)) =
        fun T => ((left q (bulk u v hJ a b (crossing a b m) f) T : ℝ) : ℂ) := by
      funext T
      by_cases hT : T ∈ below q
      · simp only [left, indicator_of_mem hT, full_product h hab]
      · simp only [left, indicator_of_notMem hT, Complex.ofReal_zero]
    rw [hx, full_smul, full_add, full_product h hab, full_product h hab, hl.2, hr.2,
      Complex.ofReal_sum, Complex.ofReal_sum, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    rw [hd, hadd, hc, hc, integral_add (hr.1 y).ofReal (hl.1 y).ofReal, integral_complex_ofReal,
      integral_complex_ofReal, add_comm]
  | zero =>
    have h0 := full_smul (i := i) (j := j) (u := u) (v := v) hJ 0 (0 : Field I N)
    simp only [map_zero, zero_mul] at h0
    have hz : left q (full u v hJ i j (0 : Field I N)) = fun _ => 0 := by
      funext T
      by_cases hT : T ∈ below q
      · simp only [left, indicator_of_mem hT, h0]
      · simp only [left, indicator_of_notMem hT]
    simp only [mul_zero, h0, map_zero, hz, integral_zero, Finset.sum_const_zero]
  | add F H _ _ hF hH =>
    rw [mul_add, full_add, hF, hH, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    rw [map_add, hadd, integral_add (integrable_left h hJ hq hQ x y _)
      (integrable_left h hJ hq hQ x y _)]
  | smul c F _ hF =>
    rw [MvPolynomial.smul_eq_C_mul, mul_left_comm, full_smul, hF, mul_left_comm, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    rw [MvPolynomial.pderiv_C_mul, hsmul, integral_const_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
