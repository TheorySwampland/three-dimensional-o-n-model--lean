module

public import ONModel3D.StatisticalMechanics.FixedCenter.Test
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Isotropic
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Coordinate
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OddReading
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! The two separate conjugations of center-plane/twoblock.md, lines 34–41.
Averaging one block at a time replaces its complex word by its real part. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
open Radial
open Longitudinal (axisFlip axisFlip_self axisFlip_other)
open scoped ComplexConjugate

variable {N : ℕ+} {A : Finset (Fin N)} {i j : Fin N} {D : Split A i j}
  {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem word_conj {V : Type} (p : Letters V) (z : V → ℝ × ℝ) :
    word p (fun x => ((z x).1, -(z x).2)) = conj (word p z) := by
  induction p with
  | nil => simp [word]
  | cons ib p ih =>
    obtain ⟨x, b⟩ := ib
    have hl : letter b ((z x).1, -(z x).2) = conj (letter b (z x)) := by
      cases b <;> simp [letter]
    rw [word, hl, ih, word, map_mul]

private theorem integral_average (hμ : IsIsotropic μ)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) {F G : SpinConfiguration N → ℂ} (hf : Continuous F)
    (he : ∀ s, (F s + F (rotateConfig U s)) / 2 = G s) :
    (∫ s, F s ∂μ.toMeasure) = ∫ s, G s ∂μ.toMeasure := by
  have hi : (∫ s, F (rotateConfig U s) ∂μ.toMeasure) = ∫ s, F s ∂μ.toMeasure := by
    rw [← integral_map (rotateConfig U).measurable.aemeasurable hf.aestronglyMeasurable]
    change (∫ s, F s ∂(rotateLaw U μ).toMeasure) = _
    rw [hμ U]
  simp_rw [← he]
  rw [integral_div, integral_add (g := fun s => F (rotateConfig U s))
      (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hf.comp (rotateConfig U).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)),
    hi]
  ring

theorem Mirrors.integral_joint (h : Mirrors D) (hμ : IsIsotropic μ) (p q : Letters Site) :
    (∫ s, joint D p q s ∂μ.toMeasure) =
      Complex.ofReal (∫ s, (FixedCenter.first D p s).re * (FixedCenter.second D q s).re
        ∂μ.toMeasure) := by
  obtain ⟨U, hU⟩ := h.first
  obtain ⟨V, hV⟩ := h.second
  let F (s : SpinConfiguration N) := ((FixedCenter.first D p s).re : ℂ) * FixedCenter.second D q s
  have hf : Continuous F :=
    (Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_first D p))).mul
      (continuous_second D q)
  rw [← integral_complex_ofReal]
  refine (integral_average hμ U (G := F) (continuous_joint D p q) ?_).trans
    (integral_average hμ V hf ?_)
  · intro s
    have he (x : Site) : D.coord (rotateConfig U s x) =
        (((D.coord (s x)).1.1, -(D.coord (s x)).1.2), (D.coord (s x)).2) := hU _
    have h1 : FixedCenter.first D p (rotateConfig U s) = conj (FixedCenter.first D p s) := by
      simp only [FixedCenter.first, he]
      exact word_conj p (fun x => (D.coord (s x)).1)
    have h2 : FixedCenter.second D q (rotateConfig U s) = FixedCenter.second D q s := by
      simp only [FixedCenter.second, he]
    rw [joint, joint, h1, h2, ← add_mul, ← div_mul_eq_mul_div, ← Complex.re_eq_add_conj]
  · intro s
    have he (x : Site) : D.coord (rotateConfig V s x) =
        ((D.coord (s x)).1, (D.coord (s x)).2.1, -(D.coord (s x)).2.2) := hV _
    have h1 : FixedCenter.first D p (rotateConfig V s) = FixedCenter.first D p s := by
      simp only [FixedCenter.first, he]
    have h2 : FixedCenter.second D q (rotateConfig V s) = conj (FixedCenter.second D q s) := by
      simp only [FixedCenter.second, he]
      exact word_conj q (fun x => (D.coord (s x)).2)
    dsimp only [F]
    rw [h1, h2, ← mul_add, mul_div_assoc, ← Complex.re_eq_add_conj, Complex.ofReal_mul]

theorem mirrors_two : Mirrors splitTwo := by
  constructor
  · refine ⟨LinearIsometryEquiv.refl ℝ _, fun s => ?_⟩
    rw [show -(splitTwo.coord s).1.2 = (splitTwo.coord s).1.2 from neg_zero]
    rfl
  · refine ⟨LinearIsometryEquiv.refl ℝ _, fun s => ?_⟩
    rw [show -(splitTwo.coord s).2.2 = (splitTwo.coord s).2.2 from neg_zero]
    rfl

theorem mirrors_three : Mirrors splitThree := by
  constructor
  · refine ⟨LinearIsometryEquiv.refl ℝ _, fun s => ?_⟩
    rw [show -(splitThree.coord s).1.2 = (splitThree.coord s).1.2 from neg_zero]
    rfl
  · refine ⟨axisFlip 2, fun s => ?_⟩
    change ((axisFlip 2 s.val 0, (0 : ℝ)), axisFlip 2 s.val 1, axisFlip 2 s.val 2) =
      ((s.val 0, 0), s.val 1, -s.val 2)
    rw [axisFlip_self, axisFlip_other (by decide : (0 : Fin (3 : ℕ+)) ≠ 2),
      axisFlip_other (by decide : (1 : Fin (3 : ℕ+)) ≠ 2)]

theorem mirrors_four : Mirrors splitFour := by
  constructor
  · refine ⟨axisFlip 2, fun s => ?_⟩
    change ((axisFlip 2 s.val 0, axisFlip 2 s.val 2), axisFlip 2 s.val 1, axisFlip 2 s.val 3) =
      ((s.val 0, -s.val 2), s.val 1, s.val 3)
    rw [axisFlip_self, axisFlip_other (by decide : (0 : Fin (4 : ℕ+)) ≠ 2),
      axisFlip_other (by decide : (1 : Fin (4 : ℕ+)) ≠ 2),
      axisFlip_other (by decide : (3 : Fin (4 : ℕ+)) ≠ 2)]
  · refine ⟨axisFlip 3, fun s => ?_⟩
    change ((axisFlip 3 s.val 0, axisFlip 3 s.val 2), axisFlip 3 s.val 1, axisFlip 3 s.val 3) =
      ((s.val 0, s.val 2), s.val 1, -s.val 3)
    rw [axisFlip_self, axisFlip_other (by decide : (0 : Fin (4 : ℕ+)) ≠ 3),
      axisFlip_other (by decide : (2 : Fin (4 : ℕ+)) ≠ 3),
      axisFlip_other (by decide : (1 : Fin (4 : ℕ+)) ≠ 3)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
