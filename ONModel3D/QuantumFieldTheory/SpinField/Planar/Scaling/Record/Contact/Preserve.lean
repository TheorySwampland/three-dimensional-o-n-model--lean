module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Switch

/-! Sum the conditional estimate over all pairs of prefixes.
Every original hit has both entrances. On the marked side,
dropping the entrance requirement is an upper bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E J : Type} {D A : I → Prop}

/-- The predicate cannot distinguish two middles with the same
two exposed prefixes, including their entrance labels. -/
@[expose] def External (D : I → Prop) (F : List I → Prop) : Prop :=
  ∀ p q : Prefix D, ∃ P : Prop, ∀ w, Middle p q w → (F (splice p q w) ↔ P)

private noncomputable def block (p q : Prefix D) (T : Kernel I) :=
  ∑' w, if Middle p q w then T (splice p q w) else 0

private theorem meets (h : ∀ i, A i → D i) (p q : Prefix D) (w : List I) :
    (∃ i ∈ splice p q w, A i) ↔ ∃ i ∈ w, A i := by
  constructor
  · rintro ⟨i,hi,ha⟩
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact (p.property.2.1 i hi (h i ha)).elim
      exact ⟨i,hi,ha⟩
    exact (q.property.2.1 i (List.mem_reverse.mp hi) (h i ha)).elim
  rintro ⟨i,hi,ha⟩
  exact ⟨i,List.mem_append_left _ (List.mem_append_right _ hi),ha⟩

variable [Fintype I] [DecidableEq I] [Fintype E] [Fintype J]
  {Y : J → I} {γ K : ℝ≥0∞} {a b : I} {F : List I → Prop} (g : Bridge.Graph I E)

private theorem block_switch (h : Hitting g D A Y γ K) (hy : ∀ j, D (Y j))
    (hd : ∀ i, A i → D i) (ha : ¬ D a) (hb : ¬ D b) (hf : External D F) (p q : Prefix D) :
    γ * block p q (fun w => if (∃ i ∈ w, A i) ∧ F w then Bridge.ordinary g 1 a b w else 0) ≤
    K * ∑ j : J, block p q
      (fun w => if F w then Marked.read g 1 a b (spendAt (Y j)) w else 0) := by
  obtain ⟨P,hP⟩ := hf p q
  by_cases hp : P
  · refine le_trans ?_ ((cut_switch g h hy ha hb p q).trans ?_)
    · apply mul_le_mul_right
      refine tsum_le_tsum fun w => ?_
      by_cases hw : Middle p q w
      · simp [hw,(hP w hw).mpr hp,meets hd,gate,ite_mul,Marked.read_one]
      simp [hw]
    apply mul_le_mul_right
    refine Finset.sum_le_sum fun j _ => tsum_le_tsum fun w => ?_
    by_cases hw : Middle p q w
    · simp [hw,(hP w hw).mpr hp]
    simp [hw]
  have hz : block p q (fun w => if (∃ i ∈ w, A i) ∧ F w then Bridge.ordinary g 1 a b w else 0) = 0 := by
    refine tsum_eq_zero_iff.mpr fun w => ?_
    by_cases hw : Middle p q w
    · simp [hw,mt (hP w hw).mp hp]
    simp [hw]
  rw [hz,mul_zero]
  exact zero_le

theorem preserve (h : Hitting g D A Y γ K) (hy : ∀ j, D (Y j))
    (hd : ∀ i, A i → D i) (ha : ¬ D a) (hb : ¬ D b) (hf : External D F) :
    γ * (∑' w, if (∃ i ∈ w, A i) ∧ F w then Bridge.ordinary g 1 a b w else 0) ≤
      K * ∑ j : J, ∑' w, if F w then Marked.read g 1 a b (spendAt (Y j)) w else 0 := by
  let X (w : List I) := if (∃ i ∈ w, A i) ∧ F w then Bridge.ordinary g 1 a b w else 0
  let Z (j : J) (w : List I) := if F w then Marked.read g 1 a b (spendAt (Y j)) w else 0
  have hx : ∀ w, X w ≠ 0 → ∃ i ∈ w, D i := by
    intro w hw
    unfold X at hw
    split at hw
    · rename_i he
      obtain ⟨i,hi,he'⟩ := he.1
      exact ⟨i,hi,hd _ he'⟩
    contradiction
  have hu (j : J) : (∑' p : Prefix D, ∑' q : Prefix D, block p q (Z j)) ≤ ∑' w, Z j w :=
    cut_le D (Z j)
  change γ * (∑' w, X w) ≤ K * ∑ j : J, ∑' w, Z j w
  refine le_trans ?_ (mul_le_mul_right (Finset.sum_le_sum fun j _ => hu j) _)
  have he : (∑' w, X w) = ∑' p : Prefix D, ∑' q : Prefix D, block p q X := cut_both X hx
  rw [he]
  simp only [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun p => tsum_le_tsum fun q => block_switch g h hy hd ha hb hf p q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
