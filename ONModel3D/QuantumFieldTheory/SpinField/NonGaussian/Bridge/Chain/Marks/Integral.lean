module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Linear
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Represent the word operator by a measure on the last radius table. This keeps all finite marked products and their marginal comparisons on the same probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

def primitiveLaw (a : I) (q : I → ℝ) :=
  (volume.restrict (Ioo 0 (q a))).map (Function.update q a)

def wordLaw : List I → (I → ℝ) → Measure (I → ℝ)
  | [], q => Measure.dirac q
  | a :: l, q => (primitiveLaw a q).bind (wordLaw l)

omit [Fintype I] [DecidableEq I] in
theorem measurable_by_eval {μ : (I → ℝ) → Measure (I → ℝ)}
    (h : ∀ F : Reading I, Measurable F → Measurable (fun q => ∫⁻ r, F r ∂μ q)) :
    Measurable μ := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simpa only [lintegral_indicator hS,setLIntegral_one] using
    h (S.indicator (fun _ => 1)) (measurable_const.indicator hS)

omit [Fintype I] in
theorem word_integral (w : List I) (q : I → ℝ) (hf : Measurable F) :
    (∫⁻ r, F r ∂wordLaw w q) = integrate w F q := by
  induction w generalizing F q with
  | nil => rw [wordLaw,lintegral_dirac' _ hf,integrate]
  | cons a l ih =>
    have hm : Measurable (wordLaw l) := by
      apply measurable_by_eval
      intro H hh
      simp_rw [ih _ hh]
      exact measurable_integrate l hh
    rw [wordLaw,Measure.lintegral_bind hm.aemeasurable hf.aemeasurable]
    simp_rw [ih _ hf]
    rw [primitiveLaw,lintegral_map (measurable_integrate _ hf) (measurable_change _ _)]
    rfl

def stepLaw (b : Kernel I) (q : I → ℝ) :=
  Measure.sum fun w : List I => b w • wordLaw w q

omit [Fintype I] in
theorem step_integral (b : Kernel I) (q : I → ℝ) (hf : Measurable F) :
    (∫⁻ r, F r ∂stepLaw b q) = act b F q := by
  simp only [stepLaw,lintegral_sum_measure,lintegral_smul_measure,smul_eq_mul,
    word_integral _ _ hf,act]

def law (b : Kernel I) : ℕ → (I → ℝ) → Measure (I → ℝ)
  | 0, q => Measure.dirac q
  | k+1, q => (stepLaw b q).bind (law b k)

theorem law_integral (b : Kernel I) (k : ℕ) (q : I → ℝ) (hf : Measurable F) :
    (∫⁻ r, F r ∂law b k q) = iterate b k F q := by
  induction k generalizing F q with
  | zero => rw [law,lintegral_dirac' _ hf,iterate]
  | succ k ih =>
    have hm : Measurable (law b k) := by
      apply measurable_by_eval
      intro H hh
      simp_rw [ih _ hh]
      exact measurable_iterate _ hh _
    rw [law,Measure.lintegral_bind hm.aemeasurable hf.aemeasurable]
    simp_rw [ih _ hf]
    rw [step_integral _ _ (measurable_iterate _ hf _)]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
