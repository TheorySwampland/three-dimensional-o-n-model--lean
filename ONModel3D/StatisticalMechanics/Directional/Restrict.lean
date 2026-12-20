module

public import ONModel3D.StatisticalMechanics.Directional.Symbol

/-! Restriction of a record to a finite word and measurability of
window observables. See ising-ii/random.md, lines 32 and 112–114. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β)

def word (B : Finset Site) (z : M.Record) : M.Word B := fun i => z i.val

theorem word_measurable (B : Finset Site) : Measurable (M.word B) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply i.val

theorem word_singleton (B : Finset Site) (u : M.Word B) :
    MeasurableSet ({u} : Set (M.Word B)) := by
  let : MeasurableSingletonClass M.Letter := ⟨M.letter_singleton⟩
  exact measurableSet_singleton u

theorem extend_word (B : Finset Site) (z : M.Record) (i : Site) (hi : i ∈ B) :
    M.extend B (M.word B z) i = z i := by
  simp only [extend, fill, dite_eq_left hi, word]

theorem measurable_depends {Y : Type} [MeasurableSpace Y] {f : M.Record → Y}
    {B : Finset Site} (hd : DependsOn f (B : Set Site)) : Measurable f := by
  let : MeasurableSingletonClass (M.Word B) := ⟨M.word_singleton B⟩
  have he : f = (f ∘ M.extend B) ∘ M.word B :=
    funext fun z => hd fun i hi => (M.extend_word B z i hi).symm
  rw [he]
  exact (measurable_of_finite _).comp (M.word_measurable B)

theorem post_depends (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    DependsOn (fun z => (M.post B μ z).law) (B : Set Site) := by
  intro z w h
  have he : M.likelihood B z = M.likelihood B w := by
    funext σ
    exact Finset.prod_congr rfl fun i hi => congrArg (M.prob (σ i)) (h i hi)
  apply Subtype.ext
  simp only [Density.law, post, mass, he]

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
