module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sparse exact records. In every cube of radius r, only order r²l
free sites lie within l of the record. This is the only property of a
union of rectangles used by the comparison of two white panels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open Finset StatisticalMechanics
open Window.Bridge
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

variable {S T V J : Finset Site} {Q P : ℝ} {c : Site} {r l : ℕ}

def Thin (S : Finset Site) (Q : ℝ) : Prop :=
  ∀ (c : Site) (r l : ℕ), 1 ≤ r → 1 ≤ l → ∀ V : Finset Site, V ⊆ move c (box (2*r)) →
    (∀ x ∈ V, x ∉ S ∧ ∃ y ∈ S, dist x y ≤ (l:ℝ)) → (V.card : ℝ) ≤ Q * (r:ℝ)^2 * l

namespace Thin

theorem nonneg (h : Thin S Q) : 0 ≤ Q := by
  simpa using h 0 1 1 le_rfl le_rfl ∅ (empty_subset _) (by simp)

theorem mono (h : Thin S Q) (hq : Q ≤ P) : Thin S P := fun c r l hr hl V hv hs =>
  (h c r l hr hl V hv hs).trans (by gcongr)

theorem empty : Thin ∅ 0 := by
  intro c r l _ _ V _ hs
  have : V = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨_,y,hy,_⟩ := hs x hx
    simp at hy
  simp [this]

theorem union (h : Thin S Q) (h' : Thin T P) : Thin (S ∪ T) (Q + P) := by
  classical
  intro c r l hr hl V hv hs
  let A := V.filter fun x => ∃ y ∈ S, dist x y ≤ (l:ℝ)
  have ha := h c r l hr hl A ((filter_subset _ _).trans hv) fun x hx => by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact ⟨fun hm => (hs x hx).1 (mem_union_left _ hm),he⟩
  have hb := h' c r l hr hl (V \ A) (sdiff_subset.trans hv) fun x hx => by
    obtain ⟨hx,he⟩ := mem_sdiff.mp hx
    obtain ⟨hn,y,hy,hd⟩ := hs x hx
    refine ⟨fun hm => hn (mem_union_right _ hm),y,?_,hd⟩
    exact (mem_union.mp hy).resolve_left fun hy => he (mem_filter.mpr ⟨hx,y,hy,hd⟩)
  have hc : (V.card : ℝ) = (V \ A).card + A.card := by
    exact_mod_cast (card_sdiff_add_card_eq_card (filter_subset _ _ : A ⊆ V)).symm
  rw [hc]
  linarith only [ha,hb]

private theorem tube_card (hr : 1 ≤ r) (hl : 1 ≤ l) (hv : V ⊆ move c (box (2*r)))
    (i : Fin 3) (z : ℤ) :
    ((Icc (z-l) (z+l)).biUnion fun n => V.filter fun x => x i = n).card ≤ 3*l*(5*r)^2 := by
  have he : (Icc (z-(l:ℤ)) (z+l)).card ≤ 3*l := by rw [Int.card_Icc]; omega
  exact (card_biUnion_le_card_mul _ _ _ (fun n _ => slab_card hv i n)).trans
    (Nat.mul_le_mul he (Nat.pow_le_pow_left (by omega) _))

theorem rectangle (e : Site × Site) : Thin (rect e) 450 := by
  intro c r l hr hl V hv hs
  let F (z : ℤ) (i : Fin 3) := (Icc (z-(l:ℤ)) (z+l)).biUnion fun n => V.filter fun x => x i = n
  have hc : V ⊆ univ.biUnion fun i : Fin 3 => F (e.1 i) i ∪ F (e.2 i) i := by
    intro x hx
    obtain ⟨hn,y,hy,hd⟩ := hs x hx
    obtain ⟨i,hi⟩ := not_forall.mp (mt mem_rect.mpr hn)
    have hu := (dist_pi_le_iff (Nat.cast_nonneg l)).mp hd i
    rw [Int.dist_eq] at hu
    have h := abs_le.mp (show |x i - y i| ≤ (l:ℤ) by exact_mod_cast hu)
    have hh := mem_rect.mp hy i
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_union.mpr ?_⟩
    rcases not_and_or.mp hi with hi|hi
    · exact Or.inl (mem_biUnion.mpr ⟨x i,mem_Icc.mpr (by omega),mem_filter.mpr ⟨hx,rfl⟩⟩)
    exact Or.inr (mem_biUnion.mpr ⟨x i,mem_Icc.mpr (by omega),mem_filter.mpr ⟨hx,rfl⟩⟩)
  have hb := (card_le_card hc).trans (card_biUnion_le_card_mul _ _ (2*(3*l*(5*r)^2))
    fun i _ => (card_union_le _ _).trans (by
      have h₁ : (F (e.1 i) i).card ≤ 3*l*(5*r)^2 := tube_card hr hl hv i (e.1 i)
      have h₂ : (F (e.2 i) i).card ≤ 3*l*(5*r)^2 := tube_card hr hl hv i (e.2 i)
      omega))
  rw [card_univ,Fintype.card_fin] at hb
  have hb' : (V.card : ℝ) ≤ 3*(2*(3*(l:ℝ)*(5*r)^2)) := by exact_mod_cast hb
  exact hb'.trans_eq (by ring)

theorem rectangles (K : Finset (Site × Site)) : Thin (K.biUnion rect) (450 * K.card) := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa using Thin.empty
  | insert e K he ih =>
    rw [biUnion_insert,card_insert_of_notMem he]
    exact ((rectangle e).union ih).mono (by push_cast; linarith)

end Thin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
