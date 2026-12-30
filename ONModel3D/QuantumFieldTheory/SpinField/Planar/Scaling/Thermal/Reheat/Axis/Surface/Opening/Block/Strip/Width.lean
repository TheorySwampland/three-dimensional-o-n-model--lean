module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Rect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Width

/-! Reveal a rectangle one coordinate at a time. The initial segment
of the subdivision costs a single additional known rectangle. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Strip

open StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.White.Predict.Budget
  (initial slab initial_zero initial_step mem_initial mem_slab)
open Recovery.Block.Strip (Width)
open Guard (information)

variable {β : Length.Band} {M n : ℕ} {A : ℝ}

private theorem trim (β : Length.Band) (J P Q : Finset Site) :
    information β J (P \ J) Q = information β J P Q := by
  simp only [information,Detect.Displacement.Report.Layer.cmi,Finset.union_sdiff_self_eq_union]

theorem cost (h : Sheet.Rect.Bound β n 9 A) (ha : 0 < A) (Q : Finset Site)
    (I : Finset (Fin 3)) (K : Finset (Site × Site)) (hk : K.card + I.card ≤ 9)
    (e : Site × Site) (he : Width n M I e)
    (hQ : Disjoint Q (rect e)) (hK : Disjoint Q (K.biUnion rect))
    (hs : ∀ c ∈ rect e, Disjoint Q (move c (box (2*n)))) :
    information β (K.biUnion rect) (rect e) Q ≤ (M:ℝ)^I.card * A := by
  induction I using Finset.induction_on generalizing K e with
  | empty =>
    rw [Finset.card_empty,pow_zero,one_mul]
    rcases (rect e).eq_empty_or_nonempty with ht | ⟨c,hc⟩
    · simpa [ht,information,Detect.Displacement.Report.Layer.cmi] using ha.le
    rw [← trim]
    exact h c K (by omega) _ _ (Finset.sdiff_subset.trans (he.narrow.small hc))
      (hs c hc) Finset.sdiff_disjoint hK
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hk ⊢
    have hstep (k : ℕ) : information β (K.biUnion rect) (rect (initial e i n k)) Q ≤
        k * ((M:ℝ)^I.card * A) := by
      induction k with
      | zero => simp [initial_zero,information,Detect.Displacement.Report.Layer.cmi]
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
        rw [initial_step,Guard.successive,
          Finset.union_comm (K.biUnion rect) (rect (initial e i n k)),Nat.cast_succ,add_mul,one_mul]
        exact add_le_add hprev hh
    have hf := hstep M
    rw [he.full] at hf
    rw [pow_succ',mul_assoc]
    exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Strip
