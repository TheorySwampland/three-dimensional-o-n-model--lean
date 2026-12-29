module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Measurable labels for equal or disjoint sections of positive measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory MeasurableSpace ProbabilityTheory Filter
open scoped Classical ENNReal

namespace Majority

variable {X : Type*} [MeasurableSpace X] [CountablyGenerated X]

/-- The tests do not depend on the conditional probability being sampled. -/
def test (X : Type*) [MeasurableSpace X] [CountablyGenerated X] (n : ℕ) : Set X :=
  enumerateCountable (countable_generateSetAlgebra countable_countableGeneratingSet) ∅ n

private theorem family (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :
    range (test X) = generateSetAlgebra (countableGeneratingSet X) :=
  range_enumerateCountable_of_mem _ isSetAlgebra_generateSetAlgebra.empty_mem

private theorem dense (μ : Measure X) [IsFiniteMeasure μ] : μ.MeasureDense (range (test X)) := by
  rw [family]
  apply Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite _ isSetAlgebra_generateSetAlgebra
  rw [generateFrom_generateSetAlgebra_eq,generateFrom_countableGeneratingSet]

private theorem measurable_test (n : ℕ) : MeasurableSet (test X n) :=
  (dense (0 : Measure X)).measurable _ (mem_range_self n)

def wins (μ : Measure X) (s : Set X) (n : ℕ) : Prop :=
  μ (test X n \ s) < μ (test X n ∩ s)

private theorem exists_win {μ : Measure X} [IsFiniteMeasure μ] {s : Set X}
    (hs : MeasurableSet s) (hp : 0 < μ s) : ∃ n, wins μ s n := by
  have ht := measure_ne_top μ s
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := (dense μ).approx s hs ht _ (ENNReal.toReal_pos hp.ne' ht)
  have hm : MeasurableSet (test X n) := measurable_test n
  rw [measure_symmDiff_eq hs.nullMeasurableSet hm.nullMeasurableSet,
    ENNReal.ofReal_toReal ht] at hn
  refine ⟨n,?_⟩
  unfold wins
  by_contra! hc
  apply hn.not_ge
  rw [add_comm,← measure_inter_add_sdiff s hm,inter_comm s]
  exact add_le_add_left hc _

def criterion (μ : Measure X) (s : Set X) (n : ℕ) : Prop :=
  wins μ s n ∨ ¬ ∃ k, wins μ s k

theorem hit (μ : Measure X) (s : Set X) : ∃ n, criterion μ s n := by
  by_cases h : ∃ n, wins μ s n
  · exact ⟨h.choose,Or.inl h.choose_spec⟩
  · exact ⟨0,Or.inr h⟩

/-- Label a slice by the first test on which it occupies a strict majority. -/
def tag (μ : Measure X) (s : Set X) : ℕ := Nat.find (hit μ s)

private theorem tag_wins {μ : Measure X} [IsFiniteMeasure μ] {s : Set X}
    (hs : MeasurableSet s) (hp : 0 < μ s) : wins μ s (tag μ s) :=
  (Nat.find_spec (hit μ s)).resolve_right (not_not.mpr (exists_win hs hp))

theorem tag_eq {μ : Measure X} {s t : Set X} (he : ∀ᵐ x ∂μ, x ∈ s ↔ x ∈ t) :
    tag μ s = tag μ t := by
  have hw : wins μ s = wins μ t := by
    funext n
    have hi : μ (test X n ∩ s) = μ (test X n ∩ t) :=
      measure_congr (he.mono fun _ h => (and_congr_right fun _ => h))
    have hd : μ (test X n \ s) = μ (test X n \ t) :=
      measure_congr (he.mono fun _ h => (and_congr_right fun _ => not_congr h))
    unfold wins
    rw [hi,hd]
  unfold tag
  apply Nat.find_congr'
  intro n
  unfold criterion
  rw [hw]

theorem tag_ne {μ : Measure X} [IsFiniteMeasure μ] {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hp : 0 < μ s) (hq : 0 < μ t)
    (hd : ∀ᵐ x ∂μ, ¬ (x ∈ s ∧ x ∈ t)) : tag μ s ≠ tag μ t := by
  intro he
  have h₁ := tag_wins hs hp
  have h₂ := tag_wins ht hq
  rw [he] at h₁
  let T := test X (tag μ t)
  have hst : μ (T ∩ s) ≤ μ (T \ t) :=
    measure_mono_ae <| hd.mono fun x hx hx' => ⟨hx'.1,fun h => hx ⟨hx'.2,h⟩⟩
  have hts : μ (T ∩ t) ≤ μ (T \ s) :=
    measure_mono_ae <| hd.mono fun x hx hx' => ⟨hx'.1,fun h => hx ⟨h,hx'.2⟩⟩
  exact ((lt_of_lt_of_le h₁ hst).trans_le (lt_of_lt_of_le h₂ hts).le).false

theorem measurable_tag {C : Type*} [MeasurableSpace C] (Q : Kernel C X) [IsSFiniteKernel Q]
    {S : Set (C × X)} (hs : MeasurableSet S) :
    Measurable (fun c => tag (Q c) (Prod.mk c ⁻¹' S)) := by
  have hw (n : ℕ) : MeasurableSet {c | wins (Q c) (Prod.mk c ⁻¹' S) n} := by
    have ht := (measurable_test (X := X) n).preimage
      (measurable_snd : Measurable (@Prod.snd C X))
    exact measurableSet_lt (Kernel.measurable_kernel_prodMk_left (κ := Q) (ht.diff hs))
      (Kernel.measurable_kernel_prodMk_left (κ := Q) (ht.inter hs))
  exact measurable_find (fun c => hit (Q c) (Prod.mk c ⁻¹' S)) fun n => by
    change MeasurableSet ({c | wins (Q c) (Prod.mk c ⁻¹' S) n} ∪
      {c | ∃ k, wins (Q c) (Prod.mk c ⁻¹' S) k}ᶜ)
    rw [ofPred_exists]
    exact (hw n).union (MeasurableSet.iUnion hw).compl

end Majority

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
