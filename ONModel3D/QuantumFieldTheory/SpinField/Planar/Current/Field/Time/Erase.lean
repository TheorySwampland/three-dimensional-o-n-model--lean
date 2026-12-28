module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Erase.Read

/-! The distribution of the terminal clock table agrees with the
physical law extended by a zero clock. This identity also covers
signed terminal observables, without a field-size estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Erase

open MeasureTheory NonGaussian Bridge
open Scaling.Thermal.Length
open Weak (ghost)
open Source (table)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) (S : Finset I) {h : ℝ} (hh : 0 ≤ h)
    {q : Option I → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem measurable_table : Measurable (fun p : I → ℝ => table p 0) := by
  apply Measurable.of_eval
  rintro (_|i)
  · exact measurable_const
  exact measurable_pi_apply i

theorem terminal (hr : q none = 0) (a b : I) :
    (Marked.law (ghost G S hh) q (some a) (some b)).map (fun t => t 0) =
      (Marked.law G (q ∘ some) a b).map (fun t => table (t 0) 0) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have he := total G S hh hr a b F
  have hm : Measurable (fun p : I → ℝ => F (table p 0)) := hF.comp measurable_table
  have h₀ : Measurable (fun t : History I => table (t 0) 0) :=
    measurable_table.comp (measurable_pi_apply 0)
  rw [Marked.law_total _ _ _ _ hF,Marked.law_total _ _ _ _ hm] at he
  rw [lintegral_map hF (measurable_pi_apply 0),lintegral_map hF h₀]
  exact he

theorem reading (hr : q none = 0) (a b : I)
    {F : (Option I → ℝ) → ℝ} (hf : Measurable F) :
    Chain.see (ghost G S hh) q (some a) (some b) F =
      Chain.see G (q ∘ some) a b (fun p => F (table p 0)) := by
  have h₀ : Measurable (fun t : History I => table (t 0) 0) :=
    measurable_table.comp (measurable_pi_apply 0)
  have h₁ : Measurable (fun t : History (Option I) => t 0) := measurable_pi_apply 0
  unfold Chain.see
  rw [← integral_map h₁.aemeasurable hf.aestronglyMeasurable,terminal G S hh hr a b,
    integral_map h₀.aemeasurable hf.aestronglyMeasurable]

theorem see_total {p : I → ℝ} (hp : 0 ≤ p) (a b : I)
    {F : (I → ℝ) → ℝ} (hf : Measurable F) (hn : ∀ r, 0 ≤ r → r ≤ p → 0 ≤ F r) :
    Chain.see G p a b F =
      (Marked.total G p a b (fun r => ENNReal.ofReal (F r))).toReal := by
  rw [Marked.law_total G p a b hf.ennreal_ofReal]
  exact integral_eq_lintegral_of_nonneg_ae
    ((Marked.law_bound G a b hp).mono fun t ht => hn _ ht.1 ht.2)
    (hf.comp (measurable_pi_apply 0)).aestronglyMeasurable

theorem see (hq : 0 ≤ q) (hr : q none = 0) (a b : I)
    {F : (I → ℝ) → ℝ} (hf : Continuous F) (hn : ∀ r, 0 ≤ r → r ≤ q ∘ some → 0 ≤ F r) :
    Chain.see (ghost G S hh) q (some a) (some b) (fun p => F (p ∘ some)) =
      Chain.see G (q ∘ some) a b F := by
  have hm : Measurable (fun p : Option I → ℝ => F (p ∘ some)) :=
    hf.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (some i))
  have hw (p : Option I → ℝ) (hp : 0 ≤ p) (hu : p ≤ q) : 0 ≤ F (p ∘ some) :=
    hn _ (fun i => hp (some i)) (fun i => hu (some i))
  rw [see_total _ hq _ _ hm hw,total G S hh hr a b,
    see_total G (p := q ∘ some) (fun i => hq (some i)) _ _ hf.measurable hn]
  rfl

theorem see_none (hq : 0 ≤ q) (hr : q none = 0) (b : Option I) (F : (Option I → ℝ) → ℝ) :
    Chain.see (ghost G S hh) q none b F = 0 := by
  have hz : Marked.law (ghost G S hh) q none b = 0 := by
    rw [← Measure.measure_univ_eq_zero,Marked.law_mass _ _ _ hq]
    simp [response,hr]
  rw [Chain.see,hz,integral_zero_measure]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Erase
