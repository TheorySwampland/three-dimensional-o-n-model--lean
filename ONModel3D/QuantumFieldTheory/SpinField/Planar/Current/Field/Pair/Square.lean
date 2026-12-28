module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Cost

/-! Joint moments of the two-strand site weights. An alternating
tuple at distinct sites accounts for a disjoint subset of the
marked physical coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ}
  {P : Stitch (At R n)} {m : ℕ} (t : Fin m → V)

def assemble (f : ListAt P t) (i : Fin m) : Slot P := ⟨t i,f i⟩

theorem assemble_inj : Function.Injective (assemble (P := P) t) := by
  intro f g h
  funext i
  exact eq_of_heq (Sigma.mk.inj (congrFun h i)).2

theorem assemble_of {q : Fin m → Slot P} (h : ∀ i, (q i).1 = t i) :
    ∃ f : ListAt P t, assemble t f = q := by
  have ht (i : Fin m) : ∃ s : SlotAt P (t i), (⟨t i,s⟩ : Slot P) = q i := by
    rw [← h i]
    exact ⟨_,rfl⟩
  choose f hf using ht
  exact ⟨f,funext hf⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem product_eq (P : Stitch (At R n)) :
    (pattern P).product t =
      ∑ f : ListAt P t, if Overlap.alternating (marks t f)
        then ∏ i, cost (R := R) (n := n) (t i) else 0 := by
  let F (q : Fin m → Slot P) := if Overlap.alternating (asMark P ∘ q)
    then ∏ i, atSite P (t i) (q i) else 0
  let S := Finset.univ.image (assemble (P := P) t)
  have hz (q : Fin m → Slot P) (_ : q ∈ Finset.univ) (hq : q ∉ S) : F q = 0 := by
    have he : ¬∀ i, (q i).1 = t i := by
      intro h
      obtain ⟨f,hf⟩ := assemble_of t h
      exact hq (Finset.mem_image.mpr ⟨f,Finset.mem_univ _,hf⟩)
    obtain ⟨i,hi⟩ := not_forall.mp he
    unfold F
    split
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rfl
  change (∑ q : Fin m → Slot P, F q) = _
  rw [← Finset.sum_subset (Finset.subset_univ S) hz]
  unfold S
  rw [Finset.sum_image (assemble_inj t).injOn]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [F,assemble,atSite,ite_true]
  rfl

theorem product_le (P : Stitch (At R n)) (ht : Function.Injective t) :
    (pattern P).product t ≤ ratio (width t) (signs t) P := by
  rw [product_eq,ratio_sum]
  let S := Finset.univ.image (encode (P := P) t)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun _ _ _ => reward_nonneg _ _))
  unfold S
  rw [Finset.sum_image (encode_inj t ht).injOn]
  refine Finset.sum_le_sum fun f _ => ?_
  split
  · exact observed t ht f ‹_›
  exact reward_nonneg _ _

theorem ratio_zero (P : Stitch (At R n)) (b : V → Bool) : ratio 0 b P = 1 := by
  let e : Marks (At R n) P 0 := fun _ => emptyPosition _
  have hu (w : Marks (At R n) P 0) : w = e := by
    funext x
    exact Subtype.ext (Function.Embedding.ext fun j => Fin.elim0 j.1)
  have ho : ordered b e := ⟨fun i => Fin.elim0 i.2,fun i => Fin.elim0 i.2⟩
  obtain ⟨hf⟩ := ordered_solution _ _ ho
  have h₀ : Fintype.card (pin b e).Used = 0 :=
    Nat.eq_zero_of_le_zero ((used_le b e).trans_eq (by simp))
  have he := exact_count b e hf
  rw [h₀,pow_zero,mul_one] at he
  rw [ratio,marked,Finset.sum_eq_single_of_mem e (Finset.mem_univ _) (fun w _ hw =>
    (hw (hu w)).elim),he]
  exact div_self (intensity_pos P).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end

/-! Domination by the square of a single physical Fourier word. The
opposite labels in the replicas leave the first layer unchanged. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open MeasureTheory StatisticalMechanics PhaseDiagram XY XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Overlap (alternatingCharge evenSet oddSet)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {m : ℕ} (t : Fin m → V)

def exponents (x : V) : ℤ := (width t x : ℤ) * sign (signs t x)

private theorem double_charge (X : Finset (Fin m)) :
    Trail.word t (X.val + X.val) = ∏ i ∈ X, evaluation (t i) ^ 2 := by
  rw [Trail.word,Multiset.map_add,Multiset.prod_add]
  change (∏ i ∈ X, evaluation (t i)) * (∏ i ∈ X, evaluation (t i)) = _
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => (sq _).symm

variable [Fintype V] [DecidableEq V]

theorem exponents_eq (ht : Function.Injective t) :
    integerCharge (exponents t) = alternatingCharge t := by
  have hu (x : V) (_ : x ∈ Finset.univ) (hx : x ∉ Finset.univ.image t) :
      evaluation x ^ exponents t x = 1 := by
    have he : x ∉ Set.range t := by simpa using hx
    simp [exponents,width,he]
  rw [integerCharge,← Finset.prod_subset (Finset.subset_univ _) hu,Finset.prod_image ht.injOn,
    alternatingCharge,double_charge,double_charge,evenSet,oddSet,Finset.prod_filter,Finset.prod_filter,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [exponents,two,signs_at t ht]
  by_cases h : i.val % 2 = 0
  · simp [parity,sign,h]
  have h' : i.val % 2 = 1 := by omega
  simp [parity,sign,h',div_eq_mul_inv,zpow_neg]

variable [Fintype E]

theorem square (R : Rotor V E) (ht : Function.Injective t) :
    Integrable (fun ω : Draw R => ratio (width t) (signs t) ω.2.2) (law R) ∧
    (∫ ω : Draw R, ratio (width t) (signs t) ω.2.2 ∂law R) =
      R.read (alternatingCharge t) ^ 2 := by
  let A := exponents t
  have hk : A + -A = fun x => source (0:ℕ) (signs t x) := by
    funext x
    simp [source]
  have hl : A - -A = fun x => source (width t x) (signs t x) := by
    funext x
    simp only [A,Pi.sub_apply,Pi.neg_apply,exponents,source]
    ring
  have he := paired_integral R A (-A) 0 (width t) (signs t) (signs t) hk hl
  simp only [ratio_zero,one_mul,integerCharge_neg,Rotor.read,XY.Current.fourier_inv] at he
  rw [sq,← exponents_eq t ht]
  exact he

theorem dominates (R : Rotor V E) (m : ℕ) : (overlap R).dominates R m := by
  intro t ht
  obtain ⟨hi,he⟩ := square t R ht
  rw [← he]
  exact integral_mono_of_nonneg (ae_of_all _ fun ω => (pattern ω.2.2).product_nonneg t)
    hi (ae_of_all _ fun ω => product_le t ω.2.2 ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end
