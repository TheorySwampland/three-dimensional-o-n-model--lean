module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Word
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Polarized
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ClusterLimit

/-! Reflection reverses the normal translation of the first word.
Stationarity therefore turns two inward displacements into their sum.
Reflection positivity gives the Hankel forms, while ordinary second
moments bound them uniformly in time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open MeasureTheory QFTInfra.Foundation

variable {N : ℕ+} {μ : FieldLaw N}

theorem Word.translate_zero (a : Word N) : a.translate 0 = a := by
  suffices h : (a.translate 0).test = a.test from congrArg (Word.mk a.n) h
  funext i
  apply SchwartzMap.ext
  intro y
  exact (a.translate_apply 0 i y).trans (by rw [sub_zero])

theorem Word.translate_translate (a : Word N) (x y : Point 2) :
    (a.translate x).translate y = a.translate (x + y) := by
  suffices h : ((a.translate x).translate y).test = (a.translate (x + y)).test from
    congrArg (Word.mk a.n) h
  funext i
  apply SchwartzMap.ext
  intro z
  refine ((a.translate x).translate_apply y i z).trans
    ((a.translate_apply x i (z-y)).trans (Eq.trans ?_ (a.translate_apply (x+y) i z).symm))
  rw [sub_sub, add_comm y]

theorem Word.flip_flip (a : Word N) (w : Normal) : (a.flip w).flip w = a := by
  suffices h : ((a.flip w).flip w).test = a.test from congrArg (Word.mk a.n) h
  funext i
  apply SchwartzMap.ext
  intro y
  change a.test i (w.mirror.reflect (w.mirror.reflect y)) = _
  rw [w.mirror.reflect_involutive]

theorem Word.flip_translate (a : Word N) (w : Normal) (x : Point 2) :
    (a.translate x).flip w = (a.flip w).translate (w.mirror.reflect x) := by
  suffices h : ((a.translate x).flip w).test = ((a.flip w).translate (w.mirror.reflect x)).test
    from congrArg (Word.mk a.n) h
  funext i
  apply SchwartzMap.ext
  intro y
  refine (a.translate_apply x i (w.mirror.reflect y)).trans
    (Eq.trans ?_ ((a.flip w).translate_apply (w.mirror.reflect x) i y).symm)
  change _ = a.test i (w.mirror.reflect (y - w.mirror.reflect x))
  rw [map_sub w.mirror.reflect, w.mirror.reflect_involutive]

theorem Word.Positive.translate {a : Word N} {w : Normal} (ha : a.Positive w)
    {t : ℝ} (ht : 0 ≤ t) : (a.translate (t • w.vector)).Positive w := by
  refine ⟨fun i => ?_, fun i y hy => ?_⟩
  · have he : ⇑((a.translate (t • w.vector)).test i) =
        ⇑(a.test i) ∘ Homeomorph.subRight (t • w.vector) :=
      funext (a.translate_apply (t • w.vector) i)
    rw [he]
    exact (ha.1 i).comp_homeomorph (Homeomorph.subRight (t • w.vector))
  · refine (a.translate_apply (t • w.vector) i y).trans ?_
    apply ha.2
    rw [w.level_sub, w.level_smul]
    exact sub_nonpos.mpr (hy.trans (mul_nonneg ht w.level_pos.le))

theorem wordPair_comm (μ : FieldLaw N) (a b : Word N) :
    wordPair μ a b = wordPair μ b a :=
  integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem MomentData.wordPair_translate (h : MomentData μ) (a b : Word N) (x : Point 2) :
    wordPair μ (a.translate x) (b.translate x) = wordPair μ a b := by
  rw [wordPair_eq, wordPair_eq]
  simp only [Word.translate, spatialShift_append]
  exact h.stationary (-x) _

theorem MomentData.integrable_read_sq (h : MomentData μ) (a : Word N) :
    Integrable (fun ω => (a.read ω)^2) μ.toMeasure := by
  simpa only [Word.read, sq, Fin.prod_univ_add, Fin.append_left, Fin.append_right] using
    h.integrable _ (Fin.append a.test a.test)

theorem MomentData.abs_wordPair_le (h : MomentData μ) (a b : Word N) :
    |wordPair μ a b| ≤ Real.sqrt (wordPair μ a a) * Real.sqrt (wordPair μ b b) := by
  simpa only [wordPair, sq] using
    abs_integral_mul_le_sqrt (h.integrable_read_sq a) (h.integrable_read_sq b)

theorem MomentData.gram_add (h : MomentData μ) (w : Normal) (a b : Word N) (s t : ℝ) :
    gram μ w a b (s+t) =
      wordPair μ ((a.translate (s • w.vector)).flip w) (b.translate (t • w.vector)) := by
  rw [← h.wordPair_translate _ _ (s • w.vector), Word.flip_translate, map_smul,
    w.forward.reflected, smul_neg, Word.translate_translate, neg_add_cancel, Word.translate_zero,
    Word.translate_translate, add_comm (t • w.vector), ← add_smul]
  rfl

theorem MomentData.gram_symm (h : MomentData μ) (w : Normal) (a b : Word N) (t : ℝ) :
    gram μ w a b t = gram μ w b a t := by
  calc
    _ = gram μ w a b (t+0) := by rw [add_zero]
    _ = gram μ w b a (0+t) := by
      rw [h.gram_add, h.gram_add, h.symmetry, wordPair_comm]
    _ = _ := by rw [zero_add]

theorem MomentData.continuous_gram (h : MomentData μ) (w : Normal) (a b : Word N) :
    Continuous (gram μ w a b) := by
  have hc : Continuous (fun t : ℝ =>
      Fin.append (a.flip w).test (fun i => spatialShift (-(t • w.vector)) (b.test i))) := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact continuous_const
    · simp only [Fin.append_right]
      exact (continuous_spatialShift (b.test j)).comp (continuous_id.smul continuous_const).neg
  unfold gram
  simp only [wordPair_eq]
  exact (h.continuous _).comp hc

theorem MomentData.gram_bound (h : MomentData μ) (w : Normal) (a b : Word N) (t : ℝ) :
    |gram μ w a b t| ≤ Real.sqrt (wordPair μ (a.flip w) (a.flip w)) *
      Real.sqrt (wordPair μ b b) := by
  simpa only [gram, h.wordPair_translate] using
    h.abs_wordPair_le (a.flip w) (b.translate (t • w.vector))

theorem MomentData.gram_positive (h : MomentData μ) (w : Normal) {I : Type} [Fintype I]
    (c s : I → ℝ) (hs : ∀ i, 0 ≤ s i) (a : I → Word N) (ha : ∀ i, (a i).Positive w) :
    0 ≤ ∑ i, ∑ j, c i * c j * gram μ w (a i) (a j) (s i + s j) := by
  simp only [h.gram_add, h.symmetry]
  exact h.positive w I c (fun i => (a i).translate (s i • w.vector))
    (fun i => (ha i).translate (hs i))

theorem MomentData.analytic_gram (h : MomentData μ) (w : Normal) (a b : Word N)
    (ha : a.Positive w) (hb : b.Positive w) :
    AnalyticOnNhd ℝ (gram μ w a b) (Set.Ioi 0) := by
  let u : Bool → Word N := fun i => if i then a else b
  have hu (i : Bool) : (u i).Positive w := by cases i; exact hb; exact ha
  exact analytic_of_polarized (fun i j => gram μ w (u i) (u j))
    (fun i j t _ => h.gram_symm w _ _ t)
    (fun i j => (h.continuous_gram w _ _).continuousOn)
    (fun i j => ⟨_,fun t _ => h.gram_bound w _ _ t⟩)
    (fun _ _ c s hs k => h.gram_positive w c s hs (fun i => u (k i)) (fun i => hu (k i)))
    true false

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
