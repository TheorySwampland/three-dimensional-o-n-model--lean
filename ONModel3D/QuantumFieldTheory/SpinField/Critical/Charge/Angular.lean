module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Symbol
public import Mathlib.MeasureTheory.Integral.Pi

/-! The angular balance condition is precisely the degree constraint
in the two-colour site polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory Set QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

variable {α ι : Type}

theorem integral_symbol_product (w : Profile) (E : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (∫ z, ∏ i ∈ E, symbol (p i) (q i) z ∂rotorLaw w) =
      if (E.filter p).card = (E.filter q).card then
        (radial E.card w.val (E.filter p).card : ℂ) else 0 := by
  simp_rw [symbol_product]
  rw [rotorLaw,integral_prod_mul
    (fun u => ((amplitude E.card (E.filter p).card u *
      amplitude E.card (E.filter q).card u : ℝ) : ℂ))
    (fun z : Circle => z.val^(E.filter p).card * conj (z.val^(E.filter q).card)),
    angular_orthogonality]
  split
  · next h =>
      rw [← h,mul_one]
      simp_rw [amplitude_sq]
      rw [integral_complex_ofReal,integral_lineLaw_moment]
  · rw [mul_zero]

variable [DecidableEq ι] {E : Finset α} {X Y : α ↪ ι} {s : Finset ι}

theorem count_selected (E : Finset α) (X : α ↪ ι) (s : Finset ι) :
    (E.filter fun i => X i ∈ s).card = (s ∩ E.map X).card := by
  rw [Finset.inter_comm,← Finset.filter_mem_eq_inter,Finset.filter_map,Finset.card_map]
  rfl

theorem count_balance (hd : Disjoint (E.map X) (E.map Y))
    (hs : s ⊆ E.map X ∪ E.map Y) :
    (E.filter fun i => X i ∈ s).card = (E.filter fun i => Y i ∉ s).card ↔ s.card = E.card := by
  have hsum : (s ∩ E.map X).card + (s ∩ E.map Y).card = s.card := by
    rw [← Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr hs]
  have hc := Finset.card_filter_add_card_filter_not (s := E) (fun i => Y i ∈ s)
  rw [count_selected] at hc
  rw [count_selected]
  omega

theorem integral_symbol_polar (w : Profile) (hd : Disjoint (E.map X) (E.map Y))
    (hs : s ⊆ E.map X ∪ E.map Y) :
    (∫ z, ∏ i ∈ E, symbol (X i ∈ s) (Y i ∉ s) z ∂rotorLaw w) =
      (polar (E.map X) (E.map Y) E.card 0 (radial E.card w.val) s : ℂ) := by
  rw [integral_symbol_product,polar]
  simp only [count_balance hd hs,hs,true_and,zero_add]
  by_cases h : s.card = E.card <;> simp [count_selected,h]

theorem integral_symbol_complement (w : Profile) {τ : ι ↪ ι} {R : Finset ι}
    (hd : Disjoint (E.map (X.trans τ)) (E.map (Y.trans τ)))
    (hx : E.map X ⊆ R) (hy : E.map Y ⊆ R) (s : Finset ι) :
    (∫ z, ∏ i ∈ E, symbol (X i ∉ s) (Y i ∈ s) z ∂rotorLaw w) =
      (polar (E.map (X.trans τ)) (E.map (Y.trans τ)) E.card 0 (radial E.card w.val)
        (((R \ s).map τ) ∩ (E.map (X.trans τ) ∪ E.map (Y.trans τ))) : ℂ) := by
  rw [← integral_symbol_polar w hd Finset.inter_subset_right]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => Finset.prod_congr rfl fun i hi => ?_
  have hxi : X i ∈ R := hx ((Finset.mem_map' X).mpr hi)
  have hyi : Y i ∈ R := hy ((Finset.mem_map' Y).mpr hi)
  have hx' : τ (X i) ∈ E.map (X.trans τ) := (Finset.mem_map' (X.trans τ)).mpr hi
  have hy' : τ (Y i) ∈ E.map (Y.trans τ) := (Finset.mem_map' (Y.trans τ)).mpr hi
  simp only [Finset.mem_inter,Finset.mem_union,hx',hy',true_or,or_true,and_true,
    Function.Embedding.trans_apply,Finset.mem_map',Finset.mem_sdiff,hxi,hyi,true_and,not_not]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
