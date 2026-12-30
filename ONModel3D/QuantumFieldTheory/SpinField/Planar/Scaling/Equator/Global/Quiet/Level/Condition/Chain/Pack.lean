module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Thin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Packing in a sparse set costs two powers of the scale ratio.
Apply the thinness test to the chosen centers, using disjoint
punctured cubes of half the radius as the nearby free sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Chain

open Finset StatisticalMechanics
open Equator.Prior.Sheet (Thin)
open Equator.Window.Bridge (in_cube)

variable {P I : Finset Site} {a : Site} {R N : ℕ} {B : ℝ}

private theorem choose (P : Finset Site) (R : ℕ) :
    ∃ I ⊆ P, (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (R:ℝ) < dist i j) ∧
      ∀ x ∈ P, ∃ i ∈ I, dist x i ≤ R := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅,Subset.refl _,by simp⟩
  | insert x P _ ih =>
    obtain ⟨I,hi,hd,hc⟩ := ih
    by_cases h : ∃ i ∈ I, dist x i ≤ R
    · exact ⟨I,hi.trans (subset_insert ..),hd,fun _ hy =>
        (mem_insert.mp hy).elim (by rintro rfl; exact h) (hc _)⟩
    have hx (y) (hy : y ∈ I) : (R:ℝ) < dist x y :=
      lt_of_not_ge fun he => h ⟨y,hy,he⟩
    refine ⟨insert x I,insert_subset_insert x hi,?_,?_⟩
    · intro y hy z hz hyz
      rcases mem_insert.mp hy with rfl | hyI
      · exact hx z ((mem_insert.mp hz).resolve_left (Ne.symm hyz))
      rcases mem_insert.mp hz with rfl | hzI
      · rw [dist_comm]; exact hx y hyI
      exact hd y hyI z hzI hyz
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨y,mem_insert_self _ _,by simp⟩
    obtain ⟨z,hz,hd⟩ := hc y hy
    exact ⟨z,mem_insert_of_mem hz,hd⟩

private theorem count (hR : 2 ≤ R) (hN : R ≤ N) (hI : I ⊆ move a (box N))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (R:ℝ) < dist i j) (h : Thin I B) :
    (I.card : ℝ) ≤ 2*B*((N:ℝ)/R)^2 := by
  let K (i : Site) := (move i (box (R/2))).erase i
  have ht : ((R/2:ℕ):ℝ) + (R/2:ℕ) ≤ R := by exact_mod_cast (show R/2 + R/2 ≤ R by omega)
  have hm : ((R/2:ℕ):ℝ) ≤ R := Nat.cast_le.mpr (by omega)
  have hk {x i : Site} (hx : x ∈ K i) : dist x i ≤ (R/2:ℕ) :=
    in_cube.mp (mem_erase.mp hx).2
  have hu : (I : Set Site).PairwiseDisjoint K := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun x hx hy => ?_
    have hx' := hk hx
    rw [dist_comm] at hx'
    exact (hd i hi j hj hij).not_ge ((dist_triangle i x j).trans ((add_le_add hx' (hk hy)).trans ht))
  have hv : I.biUnion K ⊆ move a (box (2*N)) := by
    intro x hx
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hx
    rw [in_cube]
    push_cast
    linarith only [dist_triangle x i a,hk hy,hm,in_cube.mp (hI hi),Nat.cast_le (α := ℝ) |>.mpr hN]
  have hn := h a N R (by omega) (by omega) _ hv fun x hx => by
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hx
    have hs := (hk hy).trans hm
    exact ⟨fun h' => (hd x h' i hi (mem_erase.mp hy).1).not_ge hs,i,hi,hs⟩
  have hb (i : Site) : R^3 ≤ 2*(K i).card := by
    have hi : i ∈ move i (box (R/2)) := in_cube.mpr (by simp)
    unfold K
    rw [card_erase_of_mem hi,move,card_map,PhaseDiagram.Pressure.box_card]
    have h₁ := Nat.pow_le_pow_left (show R ≤ 2*(R/2)+1 by omega) 3
    have h₂ := Nat.pow_le_pow_left hR 3
    omega
  have hc : I.card * R^3 ≤ 2 * (I.biUnion K).card := by
    rw [card_biUnion hu,mul_sum]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := I) fun i _ => hb i
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_right _ (pow_pos hr 3)
  refine le_trans (b := 2*((I.biUnion K).card:ℝ)) (by exact_mod_cast hc)
    ((mul_le_mul_of_nonneg_left hn zero_le_two).trans_eq ?_)
  field_simp

def piece (P : Finset Site) (R : ℕ) (x : Site) := P ∩ move x (box R)

theorem pack (hR : 2 ≤ R) (hN : R ≤ N) (hp : P ⊆ move a (box N))
    (h : ∀ J ⊆ P, Thin J B) :
    ∃ I ⊆ P, I.biUnion (piece P R) = P ∧ (I.card : ℝ) ≤ 2*B*((N:ℝ)/R)^2 := by
  obtain ⟨I,hi,hd,hc⟩ := choose P R
  refine ⟨I,hi,Subset.antisymm (biUnion_subset.mpr fun _ _ => inter_subset_left) ?_,
    count hR hN (hi.trans hp) hd (h I hi)⟩
  intro x hx
  obtain ⟨i,hi,he⟩ := hc x hx
  exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hx,in_cube.mpr he⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Chain
end
