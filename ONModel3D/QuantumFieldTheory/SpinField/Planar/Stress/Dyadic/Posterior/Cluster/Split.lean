module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Scale

/-! Replacing one entry of a local record by an independent copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory

namespace Cluster

variable {E : Type} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]

private theorem independent (n : ℕ) (k : Fin n) (F : Fin n → E → ℝ) :
    cumulant (P.prod P) n (fun l x => if l = k then F l x.1 else F l x.2) = 0 := by
  have ha (f : E → ℝ) : (∫ x, f x.1 ∂P.prod P) = ∫ x, f x ∂P := by
    rw [integral_fun_fst f, probReal_univ, one_smul]
  have hb (f : E → ℝ) : (∫ x, f x.2 ∂P.prod P) = ∫ x, f x ∂P := by
    rw [integral_fun_snd f, probReal_univ, one_smul]
  have hc (f g : E → ℝ) : (∫ x, f x.2 * g x.1 ∂P.prod P) =
      (∫ x, g x ∂P) * ∫ x, f x ∂P := by
    simp_rw [mul_comm (f _)]
    exact integral_prod_mul g f
  have hd (f g : E → ℝ) : (∫ x, f x.2 * g x.2 ∂P.prod P) = ∫ x, f x * g x ∂P :=
    hb (fun x => f x * g x)
  have he (f g h : E → ℝ) : (∫ x, f x.1 * g x.2 * h x.2 ∂P.prod P) =
      (∫ x, f x ∂P) * ∫ x, g x * h x ∂P := by
    simp_rw [mul_assoc (f _)]
    exact integral_prod_mul f (fun x => g x * h x)
  have hf (f g h : E → ℝ) : (∫ x, f x.2 * g x.1 * h x.2 ∂P.prod P) =
      (∫ x, g x ∂P) * ∫ x, f x * h x ∂P := by
    simp_rw [mul_comm (f _) (g _)]
    exact he g f h
  have hg (f g h : E → ℝ) : (∫ x, f x.2 * g x.2 * h x.1 ∂P.prod P) =
      (∫ x, h x ∂P) * ∫ x, f x * g x ∂P :=
    hc (fun x => f x * g x) h
  rcases n with _ | (_ | (_ | (_ | n)))
  · rfl
  · rfl
  · fin_cases k <;> simp [cumulant, ha, hb, hc, integral_prod_mul]
    ring
  · fin_cases k <;> simp [cumulant, ha, hb, hc, hd, he, hf, hg, integral_prod_mul] <;> ring
  · rfl

variable {n : ℕ} {Q : Measure (Data n)} [IsProbabilityMeasure Q] {I : Type}
    {c B R : ℝ}

def splice (k : Fin n) (x : Data n × Data n) : Data n :=
  fun l => if l = k then x.1 l else x.2 l

theorem measurable_splice (k : Fin n) : Measurable (splice k) := by
  refine Measurable.of_eval fun l => ?_
  by_cases h : l = k
  · simp only [splice, ite_eq_left h]
    exact (measurable_pi_apply l).comp measurable_fst
  · simp only [splice, ite_eq_right h]
    exact (measurable_pi_apply l).comp measurable_snd

def separate (Q : Measure (Data n)) (k : Fin n) : Measure (Data n) :=
  (Q.prod Q).map (splice k)

def distance (Q : Measure (Data n)) (k : Fin n) : ℝ :=
  tvDist Q (separate Q k)

instance probability_separate (k : Fin n) : IsProbabilityMeasure (separate Q k) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_splice k).aemeasurable).mpr inferInstance

theorem separate_cumulant (k : Fin n) (y : I × Fin 2 → ℝ) (i : Fin n → I) :
    cumulant (separate Q k) n (value y i) = 0 := by
  rw [separate, cumulant_map (measurable_splice k) (measurable_value y i)]
  have he : (fun l => value y i l ∘ splice k) =
      (fun l (x : Data n × Data n) => if l = k then value y i l x.1 else value y i l x.2) := by
    funext l x
    by_cases h : l = k <;> simp only [value, Function.comp_apply, splice, h, ite_true, ite_false]
  rw [he]
  exact independent n k _

omit [IsProbabilityMeasure P] in
theorem Square.map {H : Type} [MeasurableSpace H] {F : H → ℝ} {g : E → H} {A : ℝ}
    (hf : Square P (fun x => F (g x)) A) (hg : Measurable g) (hm : Measurable F) :
    Square (P.map g) F A := by
  have hs := (hm.pow_const 2).aestronglyMeasurable (μ := P.map g)
  refine ⟨hm, (integrable_map_measure hs hg.aemeasurable).mpr hf.integrable, ?_⟩
  rw [integral_map hg.aemeasurable hs]
  exact hf.le

theorem Envelope.separate {y : I × Fin 2 → ℝ} {i : Fin n → I}
    (h : Envelope Q (value y i) c B R) (k : Fin n) :
    Envelope (separate Q k) (value y i) c B R := by
  intro l d
  refine Square.map ?_ (measurable_splice k) (h l d).measurable
  by_cases he : l = k
  · have hp : MeasurePreserving Prod.fst (Q.prod Q) Q := measurePreserving_fst
    simpa only [value, splice, ite_eq_left he] using (h l d).comap hp
  · have hp : MeasurePreserving Prod.snd (Q.prod Q) Q := measurePreserving_snd
    simpa only [value, splice, ite_eq_right he] using (h l d).comap hp

theorem cumulant_distance {y : I × Fin 2 → ℝ} {i : Fin n → I}
    (hc : 0 < c) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (h : Envelope Q (value y i) c B R) (k : Fin n) :
    |cumulant Q n (value y i)| ≤ cost c B * R ^ 3 * Real.sqrt (distance Q k) := by
  simpa only [separate_cumulant, sub_zero, distance] using cumulant_gap hc hB hR h (h.separate k)

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
