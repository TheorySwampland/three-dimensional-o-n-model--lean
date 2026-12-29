module

public import UniqueCFT.Entropy.Kosaki.ProductTotal
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Measurable rectangles are total for complex square-integrable functions under a joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm

open MeasureTheory Set

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- The two measurable sides of a rectangle. -/
abbrev Rectangle (A B : Type*) [MeasurableSpace A] [MeasurableSpace B] :=
  {s : Set A // MeasurableSet s} × {t : Set B // MeasurableSet t}

/-- A rectangle indicator in complex L² for an arbitrary finite joint measure. -/
def rectangleLp (q : Measure (A × B)) [IsFiniteMeasure q] (R : Rectangle A B) : Lp ℂ 2 q :=
  indicatorConstLp 2 (R.1.property.prod R.2.property) (measure_ne_top q _) 1

theorem dense_rectangleLp (q : Measure (A × B)) [IsFiniteMeasure q] :
    Dense (Submodule.span ℂ (range (rectangleLp q)) : Set (Lp ℂ 2 q)) := by
  let S := Submodule.span ℂ (range (rectangleLp q))
  let P := S.topologicalClosure
  let : CompleteSpace P := S.isClosed_topologicalClosure.isComplete.completeSpace_coe
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  change P = ⊤
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun f hf => ?_
  rw [Submodule.mem_bot]
  have hi := (Lp.memLp f).integrable (by norm_num)
  have hRect (s : Set A) (t : Set B) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ∫ x in s ×ˢ t, f x ∂q = 0 := by
    have hmem : rectangleLp q (⟨s, hs⟩, ⟨t, ht⟩) ∈ P :=
      S.le_topologicalClosure (Submodule.subset_span (mem_range_self _))
    have hInner := (Submodule.mem_orthogonal P f).mp hf _ hmem
    change inner ℂ (indicatorConstLp 2 (hs.prod ht) (measure_ne_top q _) (1 : ℂ)) f = 0 at hInner
    simpa [L2.inner_indicatorConstLp_eq_inner_setIntegral] using hInner
  have hReal {g : A × B → ℝ} (hg : Integrable g q)
      (h : ∀ (s : Set A) (t : Set B), MeasurableSet s → MeasurableSet t →
        ∫ x in s ×ˢ t, g x ∂q = 0) :
      ∀ s, MeasurableSet s → ∫ x in s, g x ∂q = 0 := by
    refine UniqueCFT.Entropy.Kosaki.setIntegral_zero_of_pi hg le_rfl
      generateFrom_prod isPiSystem_prod
      ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, univ_prod_univ⟩ ?_
    rintro _ ⟨s, hs, t, ht, rfl⟩
    exact h s t hs ht
  have hre := hReal hi.re fun s t hs ht => by
    rw [integral_re hi.integrableOn, hRect s t hs ht]
    simp
  have him := hReal hi.im fun s t hs ht => by
    rw [integral_im hi.integrableOn, hRect s t hs ht]
    simp
  apply Lp.ext
  have hz := hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => by
    apply Complex.ext
    · have h := hre s hs
      rw [integral_re (μ := q.restrict s) hi.integrableOn] at h
      exact h
    · have h := him s hs
      rw [integral_im (μ := q.restrict s) hi.integrableOn] at h
      exact h
  exact hz.trans (Lp.coeFn_zero ℂ 2 q).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm
end
