module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Attach

/-! A visit with a terminal reading. The reading only sees the final
radii, so either end of the word can be disclosed first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I} {A D : I → Prop}

def read (q : I → ℝ) (a b : I) (A : I → Prop) (F : Reading I) : ℝ≥0∞ :=
  ∑' w, mark A w * Marked.read G q a b F w

variable {F : Reading I}

theorem read_one (q : I → ℝ) (a b : I) (A : I → Prop) :
    read G q a b A 1 = visit G q a b A := by
  simp only [read,visit,tested,Marked.read_one]

theorem read_swap (q : I → ℝ) (a b : I) (A : I → Prop) (hF : Measurable F) :
    read G q a b A F = read G q b a A F := by
  rw [read,read,← (List.reverse_involutive.toPerm _).tsum_eq]
  refine tsum_congr fun w => ?_
  change mark A w.reverse * Marked.read G q a b F w.reverse = _
  have hm : mark A w.reverse = mark A w := by simp [mark]
  rw [hm]
  apply congrArg (mark A w * ·)
  apply (ENNReal.mul_right_inj (Z_pos G q).ne' (Z_top G q)).mp
  rw [← bare_word G hF,← bare_word G hF,Chain.Site.bare_reverse,
    Signed.integrate_reverse _ ((measurable_Z G).mul hF)]

theorem visit_swap (q : I → ℝ) (a b : I) (A : I → Prop) :
    visit G q a b A = visit G q b a A := by
  rw [← read_one,← read_one]
  exact read_swap G _ _ _ _ measurable_const

private theorem read_cons (q : I → ℝ) (a b : I) (A : I → Prop) (F : Reading I) :
    read G q a b A F = ∑' w, mark A (a::w) * Marked.read G q a b F (a::w) := by
  rw [read,tsum_list,Marked.read,mul_zero,zero_add,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  intro i _ hi
  simp [Marked.read,hi]

theorem read_enter (hF : Measurable F) (h : ∀ i, A i → D i) :
    read G q a b A F = enter G q a D (fun j r => read G r j b A F) := by
  have hh (w : List I) (hw : mark A w * Marked.read G q a b F w ≠ 0) :
      Height.First D (fun _ => True) w := by
    unfold mark at hw
    split at hw
    · next he =>
      obtain ⟨x,hx,hA⟩ := he
      exact Height.first_of_forall hx (h x hA) (by simp)
    exact (hw (zero_mul _)).elim
  rw [read,Cut.supported _ hh,enter]
  refine tsum_congr fun p => ?_
  have hm (v : List I) : mark A (p.word v) = mark A (p.val.2 :: v) := by
    have h₀ : (∃ i ∈ p.word v, A i) ↔ ∃ i ∈ p.val.2 :: v, A i := by
      constructor
      · rintro ⟨i,hi,ha⟩
        rcases List.mem_append.mp hi with hi | hi
        · exact (p.property.2.1 i hi (h i ha)).elim
        exact ⟨i,hi,ha⟩
      rintro ⟨i,hi,ha⟩
      exact ⟨i,List.mem_append_right _ hi,ha⟩
    simp only [mark,h₀]
  let T (v : List I) (t : History I) := Marked.read G (t 0) p.val.2 b F (p.val.2::v)
  have ht (v : List I) : Measurable (T v) :=
    (Marked.measurable_read G p.val.2 b hF (p.val.2::v)).comp (show Measurable (fun t : History I => t 0) from measurable_pi_apply 0)
  simp_rw [hm,Cut.word,Marked.split_at,read_cons]
  rw [arrival_tsum G _ _ _ _ (F := fun v t => mark A (p.val.2::v) * T v t)
    (fun v => (ht v).const_mul _)]
  exact tsum_congr fun v => (arrival_const_mul G _ _ _ _ _ (ht v)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
