module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Moments
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Gram

/-! Split the moment into the words on either side of a gap. A common
translation brings the separating plane to the origin, where reflection
of the lower word gives a pair of positive-side words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe_apply)

variable {N : ℕ+} {μ : FieldLaw N} {n : ℕ}

theorem MomentData.moment_moveTests (h : MomentData μ) (a : Fin n → SpinSpace N)
    (f : Fin n → RealTest) (w : Normal) (s : Finset (Fin n)) (t : ℝ) :
    h.moment a (moveTests w s t f) =
      wordPair μ (subword sᶜ (readings a f)) ((subword s (readings a f)).translate (t • w.vector)) := by
  rw [h.moment_apply]
  apply integral_congr_ae
  filter_upwards with ω
  change (∏ i, ω (readings a (moveTests w s t f) i)) =
    (subword sᶜ (readings a f)).read ω *
      (subword s (fun i => spatialShift (-(t • w.vector)) (readings a f i))).read ω
  rw [← Finset.prod_compl_mul_prod s, subword_read, subword_read]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [readings, moveTests, ite_eq_right (Finset.mem_compl.mp hi)]
    rfl
  · refine Finset.prod_congr rfl fun i hi => congrArg ω ?_
    apply SchwartzMap.ext
    intro x
    rw [readings, moveTests, ite_eq_left hi, spatialShift_apply, readings,
      directionTest_apply, directionTest_apply, shiftProbe_apply, sub_eq_add_neg]

private theorem translated_subword_compact (a : Fin n → SpinSpace N) {f : Fin n → RealTest}
    (hf : ∀ i, HasCompactSupport (⇑(f i))) (s : Finset (Fin n)) (z : Point 2)
    (i : Fin s.card) : HasCompactSupport (⇑(((subword s (readings a f)).translate z).test i)) := by
  let j : Fin n := s.equivFin.symm i
  have hc : HasCompactSupport (⇑(directionTest (a j) (f j))) :=
    (hf j).smul_right (f' := fun _ => a j)
  have he : ⇑(((subword s (readings a f)).translate z).test i) =
      ⇑(directionTest (a j) (f j)) ∘ Homeomorph.subRight z :=
    funext ((subword s (readings a f)).translate_apply z i)
  rw [he]
  exact hc.comp_homeomorph _

private theorem positive_split (a : Fin n → SpinSpace N) {f : Fin n → RealTest}
    {w : Normal} {s : Finset (Fin n)} {v : ℝ} (hf : ∀ i, HasCompactSupport (⇑(f i)))
    (hs : SplitAt w s v f) {z : Point 2} (hz : w.level z = -v) :
    (((subword sᶜ (readings a f)).translate z).flip w).Positive w ∧
      ((subword s (readings a f)).translate z).Positive w := by
  refine ⟨⟨fun i => ?_, ?_⟩, ⟨translated_subword_compact a hf s z, ?_⟩⟩
  · exact (translated_subword_compact a hf sᶜ z i).comp_homeomorph w.mirror.reflect.toHomeomorph
  · intro i y hy
    let j := sᶜ.equivFin.symm i
    change spatialShift (-z) (directionTest (a j) (f j)) (w.mirror.reflect y) = 0
    rw [spatialShift_apply, ← sub_eq_add_neg, directionTest_apply]
    have he : f j (w.mirror.reflect y - z) = 0 := by
      by_contra hne
      have hlt := hs.1 j (Finset.mem_compl.mp j.property) _ hne
      rw [w.level_sub, w.level_flip, hz] at hlt
      linarith
    rw [he, zero_smul]
  · intro i y hy
    let j := s.equivFin.symm i
    change spatialShift (-z) (directionTest (a j) (f j)) y = 0
    rw [spatialShift_apply, ← sub_eq_add_neg, directionTest_apply]
    have he : f j (y - z) = 0 := by
      by_contra hne
      have hlt := hs.2 j j.property _ hne
      rw [w.level_sub, hz] at hlt
      linarith
    rw [he, zero_smul]

theorem MomentData.gapAnalytic (h : MomentData μ) (a : Fin n → SpinSpace N) :
    GapAnalytic (h.moment a) := by
  intro w s v f hf hs
  let z := (-v / w.level w.vector) • w.vector
  have hz : w.level z = -v := by
    unfold z
    rw [w.level_smul, div_mul_cancel₀ _ w.level_pos.ne']
  obtain ⟨hl,hr⟩ := positive_split a hf hs hz
  refine AnalyticOnNhd.congr isOpen_Ioi (h.analytic_gram w _ _ hl hr) ?_
  intro t _
  rw [gram, Word.flip_flip, Word.translate_translate, add_comm z,
    ← Word.translate_translate, h.wordPair_translate]
  exact (h.moment_moveTests a f w s t).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
