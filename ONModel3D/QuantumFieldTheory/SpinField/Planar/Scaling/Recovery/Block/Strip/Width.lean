module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Budget
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Prefix

/-! Reveal a rectangular block of arbitrary fixed aspect ratio.
One known rectangle per direction suffices, independently of how
many subdivisions of each side are used. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report
open White.Predict.Budget Layer.Ramp Layer

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M n : ℕ}
    {I : Finset (Fin 3)} {i : Fin 3} {e : Site × Site} {A : ℝ}

def Width (n M : ℕ) (I : Finset (Fin 3)) (e : Site × Site) : Prop :=
  ∀ x ∈ rect e, ∀ i : Fin 3,
    x i < e.1 i + (if i ∈ I then (M:ℤ) else 1) * ((n:ℤ)+1)

theorem Width.full (h : Width n M (insert i I) e) :
    rect (initial e i n M) = rect e := by
  ext x
  rw [mem_initial]
  refine ⟨fun hx => hx.1,fun hx => ⟨hx,?_⟩⟩
  simpa only [edge,Finset.mem_insert_self,ite_true] using h x hx i

theorem Width.cut (h : Width n M (insert i I) e)
    (hi : i ∉ I) (k : ℕ) : Width n M I (slab e i n k) := by
  intro x hx j
  have he := mem_slab.mp hx
  by_cases hj : j = i
  · subst j
    rw [edge_step] at he
    simpa only [slab,Function.update_self,ite_eq_right hi,one_mul] using he.2.2
  simpa only [slab,Function.update_of_ne hj,Finset.mem_insert,hj,false_or] using h x he.1 j

theorem Width.narrow (h : Width n M ∅ e) : Narrow n ∅ e := by
  simpa only [Width,Narrow,Finset.notMem_empty,ite_false] using h


theorem cost (h : Bound ν n 9 A) (ha : 0 < A) (Q : Finset Site)
    (I : Finset (Fin 3)) (K : Finset (Site × Site)) (hk : K.card + I.card ≤ 9)
    (e : Site × Site) (he : Width n M I e)
    (hQ : Disjoint Q (rect e)) (hK : Disjoint Q (K.biUnion rect))
    (hs : ∀ c ∈ rect e, Disjoint Q (move c (box (2*n)))) :
    cmi ν (K.biUnion rect) (rect e) Q ≤ (M:ℝ)^I.card * A := by
  induction I using Finset.induction_on generalizing K e with
  | empty =>
    simpa only [Finset.card_empty,pow_zero,one_mul] using
      White.Predict.Budget.cost h ha Q ∅ K hk e he.narrow hQ hK hs
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hk ⊢
    have hstep (k : ℕ) : cmi ν (K.biUnion rect) (rect (initial e i n k)) Q ≤
        k * ((M:ℝ)^I.card * A) := by
      induction k with
      | zero => simp [initial_zero,cmi]
      | succ k hprev =>
        have hf : rect (initial e i n k) ⊆ rect e := fun _ hx => (mem_initial.mp hx).1
        have hl : rect (slab e i n k) ⊆ rect e := fun _ hx => (mem_slab.mp hx).1
        have hb : (insert (initial e i n k) K).card + I.card ≤ 9 := by
          have := Finset.card_insert_le (initial e i n k) K
          omega
        have hd : Disjoint Q ((insert (initial e i n k) K).biUnion rect) := by
          rw [Finset.biUnion_insert,Finset.disjoint_union_right]
          exact ⟨hQ.mono_right hf,hK⟩
        have hh := ih _ hb _ (he.cut hi k) (hQ.mono_right hl) hd
          (fun c hc => hs c (hl hc))
        rw [Finset.biUnion_insert] at hh
        rw [initial_step,Layer.Ramp.split,White.Predict.Budget.trim,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add hprev hh
    have hf := hstep M
    rw [he.full] at hf
    rw [pow_succ',mul_assoc]
    exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip
