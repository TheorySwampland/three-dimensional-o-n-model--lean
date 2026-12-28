module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Grid
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.CardEmbedding

/-! A weighted sample without any uniformity assumption on the strands.
Projection onto fixed distinct slots leaves independent draws. Thus the
cost of extracting a subtuple depends only on the number of slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap

open NonGaussian
open scoped Classical

variable {I J Γ : Type} [Fintype I] [Fintype J] {m p : ℕ}

def count (w : I → ℝ) (P : (Fin m → I) → Prop) :=
  ∑ t : Fin m → I, if P t then ∏ i, w (t i) else 0

theorem count_nonneg {w : I → ℝ} (hw : ∀ a, 0 ≤ w a) (P : (Fin m → I) → Prop) :
    0 ≤ count w P :=
  Finset.sum_nonneg fun _ _ => ite_nonneg (Finset.prod_nonneg fun _ _ => hw _) le_rfl

theorem all_slots (w : I → ℝ) (J : Type) [Fintype J] [DecidableEq J] :
    (∑ t : J → I, ∏ i, w (t i)) = (∑ x, w x) ^ Fintype.card J := by
  have h := Finset.prod_univ_sum (fun _ : J => (Finset.univ : Finset I)) (fun _ => w)
  simpa only [Fintype.piFinset_univ,Finset.prod_const,Finset.card_univ] using h.symm

theorem projection (w : I → ℝ) (P : (Fin m → I) → Prop) (e : Fin m ↪ Fin p) :
    count w (fun t : Fin p → I => P (t ∘ e)) = count w P * (∑ x, w x) ^ (p-m) := by
  let R := (Set.range e)ᶜ
  let φ : Fin m ⊕ R ≃ Fin p :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl R)).trans
      (Equiv.Set.sumCompl _)
  have hc : Fintype.card R = p-m := by
    have he := Fintype.card_congr φ
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at he
    omega
  let τ : Fin m ⊕ Fin (p-m) ≃ Fin p :=
    (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hc).symm).trans φ
  let ψ := (τ.symm.arrowCongr (Equiv.refl I)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hu := all_slots w (Fin (p-m))
  rw [Fintype.card_fin] at hu
  rw [← hu,count,count]
  calc
    _ = ∑ st : (Fin m → I) × (Fin (p-m) → I),
        (if P st.1 then ∏ i, w (st.1 i) else 0) * ∏ i, w (st.2 i) := by
      refine Fintype.sum_equiv ψ _ _ fun t => ?_
      have he : (ψ t).1 = t ∘ e := rfl
      rw [he,ite_mul,zero_mul,← Equiv.prod_comp τ (fun i => w (t i)),Fintype.prod_sum_type]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]

theorem extract_count {w : I → ℝ} (hw : ∀ a, 0 ≤ w a)
    (P : (Fin m → I) → Prop) (Q : (Fin p → I) → Prop)
    (h : ∀ t, Q t → ∃ e : Fin m ↪ Fin p, P (t ∘ e)) :
    count w Q ≤ Fintype.card (Fin m ↪ Fin p) * (count w P * (∑ a, w a) ^ (p-m)) := by
  have hn (t : Fin p → I) : 0 ≤ ∏ i, w (t i) := Finset.prod_nonneg fun _ _ => hw _
  calc
    _ ≤ ∑ t : Fin p → I, ∑ e : Fin m ↪ Fin p, if P (t ∘ e) then ∏ i, w (t i) else 0 := by
      refine Finset.sum_le_sum fun t _ => ?_
      have he (e : Fin m ↪ Fin p) :
          0 ≤ (if P (t ∘ e) then ∏ i, w (t i) else 0) := ite_nonneg (hn t) le_rfl
      split
      · next hq =>
        obtain ⟨e,he'⟩ := h t hq
        exact (ite_eq_left he').symm.le.trans
          (Finset.single_le_sum (fun i _ => he i) (Finset.mem_univ e))
      · exact Finset.sum_nonneg fun i _ => he i
    _ = _ := by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl (fun e _ => projection w P e)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]

theorem count_pair (w : I → J → ℝ) (P : (Fin m → I × J) → Prop) :
    count (fun a : I × J => w a.1 a.2) P =
      ∑ t : Fin m → I, ∑ u : Fin m → J,
        if P (fun i => (t i,u i)) then ∏ i, w (t i) (u i) else 0 := by
  rw [count,← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => I) (fun _ => J))
    _ _ (fun _ => rfl)

theorem count_fst (w : I → J → ℝ) (P : (Fin m → I) → Prop) :
    count (fun a : I × J => w a.1 a.2) (fun t => P (fun i => (t i).1)) =
      count (fun a => ∑ b, w a b) P := by
  rw [count_pair,count]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : P t
  · simp only [h,ite_true]
    simpa only [Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset J))
        (fun i j => w (t i) j)).symm
  simp [h]


def visits (w : Site → J → ℝ) (a : Site → J → Mark Γ) (t : Fin m → Site) :=
  ∑ u : Fin m → J, if alternating (fun i => a (t i) (u i)) then ∏ i, w (t i) (u i) else 0

def sumVisits (w : Site → J → ℝ) (a : Site → J → Mark Γ) (B : Finset Site) (l m : ℕ) :=
  ∑ t : Fin m → B, if NearLeg.separated l t then visits w a (fun i => (t i).val) else 0

def CanExtract (m p : ℕ) : Prop :=
  ∀ (Γ : Type) (x : Fin p → Mark Γ), ∃ e : Fin m ↪ Fin p, alternating (x ∘ e)

theorem tuple_extraction (he : CanExtract m p)
    (w : Site → J → ℝ) (a : Site → J → Mark Γ) (B : Finset Site) (l : ℕ)
    (hw : ∀ x ∈ B, ∀ i, 0 ≤ w x i) :
    NearLeg.tuples B p l (fun x => ∑ i, w x i) ≤
      Fintype.card (Fin m ↪ Fin p) * (sumVisits w a B l m * (∑ x ∈ B, ∑ i, w x i) ^ (p-m)) := by
  let W (x : B) := w x.val
  let P (t : Fin m → B × J) := NearLeg.separated l (fun i => (t i).1) ∧
    alternating (fun i => a (t i).1.val (t i).2)
  let Q (t : Fin p → B × J) := NearLeg.separated l (fun i => (t i).1)
  have ht : ∀ t, Q t → ∃ e : Fin m ↪ Fin p, P (t ∘ e) := by
    intro t hs
    obtain ⟨e,he'⟩ := he Γ (fun i => a (t i).1.val (t i).2)
    exact ⟨e,fun _ _ hij => hs (e.injective.ne hij),he'⟩
  have hc := extract_count (w := fun x : B × J => W x.1 x.2)
    (fun x => hw _ x.1.property _) P Q ht
  have hq : count (fun x : B × J => W x.1 x.2) Q =
      NearLeg.tuples B p l (fun x => ∑ i, w x i) := count_fst W (NearLeg.separated l)
  have hp : count (fun x : B × J => W x.1 x.2) P = sumVisits w a B l m := by
    rw [count_pair,sumVisits]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hs : NearLeg.separated l t <;> simp [P,hs,visits,W]
  rw [hq,hp,Fintype.sum_prod_type] at hc
  rw [Finset.sum_subtype B (fun _ => Iff.rfl)]
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap
end
