module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Bound.Definition

/-! Finite coefficient prices are closed under finite linear estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path

open Critical Reference Finset
open Reference.Action Reference.Action.Series
open Meet.Reading.Orbit
open Letter.Packet.Field
open Letter.Period.Local.Control (Bound size_mono)
open LocalTest (regular)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ}

variable {v : Model Q Δ m A} {M : ℕ}

local notation "Test" => Series (Fin r) (regular v.fixed)

namespace Priced

theorem mono {F G : Series (Fin r) (regular v.fixed) → ℝ} (h : Priced v M G) (hle : ∀ x, F x ≤ G x) : Priced v M F := by
  obtain ⟨k,p,hp,C,hC,h⟩ := h
  exact ⟨k,p,hp,C,hC,fun x => (hle x).trans (h x)⟩

theorem zero : Priced v M (fun _ : Test => 0) :=
  ⟨0,2,le_rfl,0,le_rfl,fun _ => by rw [zero_mul]⟩

theorem add {F G : Series (Fin r) (regular v.fixed) → ℝ} (hF : Priced v M F) (hG : Priced v M G) :
    Priced v M (fun x => F x + G x) := by
  obtain ⟨k,p,hp,C,hC,hF⟩ := hF
  obtain ⟨l,q,hq,D,hD,hG⟩ := hG
  refine ⟨max k l,max p q,hp.trans (le_max_left _ _),C+D,add_nonneg hC hD,fun x => ?_⟩
  rw [add_mul]
  exact add_le_add
    ((hF x).trans (mul_le_mul_of_nonneg_left (amount_mono hp (le_max_left _ _) (le_max_left _ _) x) hC))
    ((hG x).trans (mul_le_mul_of_nonneg_left (amount_mono hq (le_max_right _ _) (le_max_right _ _) x) hD))

theorem smul {F : Series (Fin r) (regular v.fixed) → ℝ} (h : Priced v M F) {d : ℝ} (hd : 0 ≤ d) : Priced v M (fun x => d*F x) := by
  obtain ⟨k,p,hp,C,hC,h⟩ := h
  exact ⟨k,p,hp,d*C,mul_nonneg hd hC,fun x =>
    (mul_le_mul_of_nonneg_left (h x) hd).trans_eq (mul_assoc _ _ _).symm⟩

theorem sum {ι : Type*} {I : Finset ι} {F : ι → Series (Fin r) (regular v.fixed) → ℝ}
    (h : ∀ i ∈ I, Priced v M (F i)) : Priced v M (fun x => ∑ i ∈ I, F i x) := by
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero (v := v) (M := M) (r := r))
  | @insert i I hi ih =>
    simp_rw [sum_insert hi]
    exact add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem max_zero {F : Series (Fin r) (regular v.fixed) → ℝ} (h : Priced v M F) : Priced v M (fun x => max (F x) 0) := by
  obtain ⟨k,p,hp,C,hC,h⟩ := h
  exact ⟨k,p,hp,C,hC,fun x => max_le (h x) (mul_nonneg hC (amount_nonneg k p x))⟩

theorem of_piece {c : Fin r →₀ ℕ} (hc : c ∈ Jet.box (Fin r) M)
    {F : regular v.fixed → ℝ} (hF : Bound F) :
    Priced v M (fun x => F (term c x)) := by
  obtain ⟨k,p,hp,C,hC,hF⟩ := hF
  exact ⟨k,p,hp,C,hC,fun x =>
    (hF _).trans (mul_le_mul_of_nonneg_left (amount_term_le hc k p x) hC)⟩

end Priced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path
end
