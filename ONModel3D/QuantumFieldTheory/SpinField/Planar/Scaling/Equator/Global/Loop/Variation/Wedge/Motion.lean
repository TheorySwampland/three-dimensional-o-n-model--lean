module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Sweep
import Mathlib.Tactic.Linarith

/-! Each observation is recentered at the moving front. The extra
length R on the far side contains every resulting history, so a single
truncated reading works for all arrival times. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.TwoSided UniqueCFT.Entropy.Sweep.Flux

variable {S : Finset Sweep.Site → ℝ} {M R : ℝ} {f : ℝ → ℝ}

private theorem recentered (hs : StripEntropy S M) (hf : Measurable f)
    (h : ∀ y, |y| < R → |f y| < R) (hr : 1 ≤ R)
    {z : ℂ} (hz : z ∈ active f univ R) :
    read S R (7*R) f z.im ≤
      Repair.pressure S (history (active f univ R) (face R (6*R) f) (clock f) z) z := by
  let d := clock f z
  have hd : 0 ≤ d := sub_nonneg.mpr hz.2.2.2
  have hd' : d < 1 := by unfold d clock; linarith only [hz.2.2.1]
  have ht : Measurable (clock f) := (hf.comp Complex.measurable_im).sub Complex.measurable_re
  have hw := window_history (active_window MeasurableSet.univ hf h) (window_face hf h (6*R)) ht z
  have hp := measurable_past (measurable_face hf R (7*R)) d
  have hu : history (active f univ R) (face R (6*R) f) (clock f) z ⊆
      past (face R (7*R) f) d := by
    intro w hw
    simp only [past, face, Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_re,
      Complex.ofReal_re, mem_ofPred_eq]
    rcases hw with hw | ⟨hw, hl⟩
    · exact ⟨hw.1, hw.2.1.trans_le (le_add_of_nonneg_right hd),
        by linarith only [hr, hw.2.2, hd']⟩
    change f w.im - w.re < d at hl
    exact ⟨hw.2.1, by linarith only [hl],
      by linarith only [hr, hd', hw.2.2.2, (abs_lt.mp (h _ hw.2.1)).2]⟩
  rw [← inside_finite hs.submod hs.site hw]
  refine le_trans (le_of_eq ?_) (inside_antitone hs.submod hs.site hw.measurable hp hu z)
  rw [← inside_translate S (d : ℂ) (B := face R (7*R) f) (fun _ => Iff.rfl)]
  have he : z + (d : ℂ) = Complex.mk (f z.im) z.im := by
    apply Complex.ext <;> simp [d, clock]
  rw [he]
  rfl

private theorem translated (ht : TranslationInvariant S) (hf : Measurable f)
    (h : ∀ y, |y| < R → |f y| < R) (hr : 1 ≤ R) :
    average S (face R (6*R) f ∪ active f univ R) = average S (face R (6*R+1) f) := by
  refine average_translate ht (window_face hf h (6*R+1))
    ((window_face hf h _).union (active_window MeasurableSet.univ hf h)) (1:ℂ) ?_
  intro z
  simp only [face, active, mem_union, mem_univ, true_and, mem_ofPred_eq, mem_Ioc,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
  constructor
  · rintro (⟨hy,hx,hb⟩ | ⟨hy,hx,hb⟩)
    · exact ⟨hy, by linarith only [hx], by linarith only [hb]⟩
    exact ⟨hy, by linarith only [hx], by linarith only [hb, (abs_lt.mp (h _ hy)).2, hr]⟩
  rintro ⟨hy,hx,hb⟩
  rcases lt_or_ge (f z.im) z.re with hz | hz
  · exact .inl ⟨hy, hz, by linarith only [hb]⟩
  exact .inr ⟨hy, by linarith only [hx], hz⟩

theorem sweep (hs : StripEntropy S M) (hf : Measurable f)
    (h : ∀ y, |y| < R → |f y| < R) (hr : 1 ≤ R)
    (hu : Untied (active f univ R) (clock f)) :
    (∫ y in Ioo (-R) R, read S R (7*R) f y) ≤
      stripCost S (2*R) (5*R+1) - stripCost S (2*R) (5*R) := by
  have ha := active_window MeasurableSet.univ hf h
  have hb := window_face hf h (6*R)
  have hd : Disjoint (active f univ R) (face R (6*R) f) :=
    disjoint_left.mpr fun _ hz hw => hz.2.2.2.not_gt hw.2.1
  have ht : Measurable (clock f) := (hf.comp Complex.measurable_im).sub Complex.measurable_re
  have : IsFiniteMeasure (volume.restrict (active f univ R)) :=
    isFiniteMeasure_restrict.mpr ha.bounded.measure_lt_top.ne
  have hi : IntegrableOn (fun z : ℂ => read S R (7*R) f z.im) (active f univ R) :=
    Integrable.of_bound ((measurable_read S hf _ _).comp Complex.measurable_im).aestronglyMeasurable
      M (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact inside_bound hs.site _ _)
  have he := over_active MeasurableSet.univ hf h (measurable_read S hf R (7*R))
    (fun _ => inside_bound hs.site _ _)
  rw [univ_inter] at he
  apply le_trans _ (increment hs hf h hr)
  rw [← translated hs.translate hf h hr, bounded_sweep hs.submod hs.translate hs.site ha hb hd ht hu,
    ← he]
  exact integral_mono_ae hi (Panel.integrable_repair_history hs.site ha hb ht)
    ((ae_restrict_mem ha.measurable).mono fun _ => recentered hs hf h hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
