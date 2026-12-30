module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Count
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Thin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The volume near the old record includes the record itself.
This version of the counting bound is inherited by every subrecord,
and adding any part of one cube wall has a fixed price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Finset StatisticalMechanics Prior.Sheet
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Window.Bridge (in_cube)

variable {J T : Finset Site} {Q P : ℝ}

/-- Count the entire l-neighbourhood of the pinned set in each box. -/
def Sparse (J : Finset Site) (Q : ℝ) : Prop :=
  ∀ (c : Site) (r l : ℕ), 1 ≤ r → 1 ≤ l → ∀ V : Finset Site, V ⊆ move c (box (2*r)) →
    (∀ x ∈ V, ∃ y ∈ J, dist x y ≤ (l:ℝ)) → (V.card : ℝ) ≤ Q * (r:ℝ)^2 * l

def shell (c : Site) (s : ℕ) : Finset Site :=
  move c (box (s+1)) \ move c (box s)

namespace Sparse

theorem thin (h : Sparse J Q) : Thin J Q :=
  fun c r l hr hl V hv hs => h c r l hr hl V hv fun x hx => (hs x hx).2

theorem restrict (h : Sparse J Q) (ht : T ⊆ J) : Sparse T Q := by
  intro c r l hr hl V hv hs
  refine h c r l hr hl V hv fun x hx => ?_
  obtain ⟨y,hy,hd⟩ := hs x hx
  exact ⟨y,ht hy,hd⟩

theorem union (h : Sparse J Q) (ht : Sparse T P) : Sparse (J ∪ T) (Q+P) := by
  classical
  intro c r l hr hl V hv hs
  let A := V.filter fun x => ∃ y ∈ J, dist x y ≤ (l:ℝ)
  have ha := h c r l hr hl A ((filter_subset _ _).trans hv) fun _ hx => (mem_filter.mp hx).2
  have hb := ht c r l hr hl (V \ A) (sdiff_subset.trans hv) fun x hx => by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,hd⟩ := hs x hx
    exact ⟨y,(mem_union.mp hy).resolve_left
      (fun h => hn (mem_filter.mpr ⟨hx,y,h,hd⟩)),hd⟩
  have hc : (V.card : ℝ) = (V \ A).card + A.card := by
    exact_mod_cast (card_sdiff_add_card_eq_card (filter_subset _ _ : A ⊆ V)).symm
  rw [hc]
  linarith only [ha,hb]

theorem translate (h : Sparse J Q) (a : Site) : Sparse (move a J) Q := by
  intro c r l hr hl V hv hs
  have he : move (-a) V ⊆ move (-a+c) (box (2*r)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    rw [in_cube]
    change dist (-a+y) (-a+c) ≤ _
    rw [dist_add_left]
    exact in_cube.mp (hv hy)
  have hc := h _ _ _ hr hl _ he fun x hx => by
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    obtain ⟨z,hz,hd⟩ := hs y hy
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    refine ⟨w,hw,?_⟩
    change dist (-a+y) w ≤ _
    rw [show w = -a+(a+w) by simp,dist_add_left]
    exact hd
  rwa [move,card_map] at hc

theorem graph {k : ℕ} {b : ℝ} (h : Covered k b J) :
    Sparse J (40000 * (|b|+1) * k) := by
  classical
  obtain ⟨g,hg⟩ := h
  intro c r l hr hl V hv hs
  let F (i : Fin k) := V.filter fun x => ∃ y, (g i).Near b y ∧ dist x y ≤ (l:ℝ)
  have hc : V ⊆ univ.biUnion F := by
    intro x hx
    obtain ⟨y,hy,hd⟩ := hs x hx
    obtain ⟨i,hi⟩ := hg y hy
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,y,hi,hd⟩⟩
  have hb : (V.card : ℝ) ≤ ∑ i, ((F i).card : ℝ) := by
    exact_mod_cast (card_le_card hc).trans card_biUnion_le
  refine hb.trans ((sum_le_sum fun i _ => (g i).count hr hl ((filter_subset _ _).trans hv)
    fun x hx => (mem_filter.mp hx).2).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem cube (a : Site) (s : ℕ) : Sparse (shell a s) 450 := by
  intro c r l hr hl V hv hs
  let F (z : ℤ) (i : Fin 3) := (Icc (z-(l:ℤ)) (z+l)).biUnion fun n => V.filter fun x => x i = n
  let d (i : Fin 3) := a i - (s:ℤ) - 1
  let u (i : Fin 3) := a i + (s:ℤ) + 1
  have hc : V ⊆ univ.biUnion fun i : Fin 3 => F (d i) i ∪ F (u i) i := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hs x hx
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    have h₁ : y-a ∈ box (s+1) := (mem_move a _).mp (by simpa using hy)
    have h₂ : y-a ∉ box s := fun h => hy' (by simpa using (mem_move a _).mpr h)
    obtain ⟨i,hi⟩ := not_forall.mp (mt (box_mem_iff _ _).mpr h₂)
    have hh := (box_mem_iff _ _).mp h₁ i
    rw [Pi.sub_apply] at hi hh
    have hu := (dist_pi_le_iff (Nat.cast_nonneg l)).mp hxy i
    rw [Int.dist_eq] at hu
    have h := abs_le.mp (show |x i - y i| ≤ (l:ℤ) by exact_mod_cast hu)
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_union.mpr ?_⟩
    rcases not_and_or.mp hi with hi|hi
    · exact Or.inl (mem_biUnion.mpr ⟨x i,mem_Icc.mpr (by dsimp [d]; omega),mem_filter.mpr ⟨hx,rfl⟩⟩)
    exact Or.inr (mem_biUnion.mpr ⟨x i,mem_Icc.mpr (by dsimp [u]; omega),mem_filter.mpr ⟨hx,rfl⟩⟩)
  have hb := (card_le_card hc).trans (card_biUnion_le_card_mul _ _ (2*(3*l*(5*r)^2))
    fun i _ => (card_union_le _ _).trans (by
      have h₁ : (F (d i) i).card ≤ 3*l*(5*r)^2 := Thin.tube_card hr hl hv i (d i)
      have h₂ : (F (u i) i).card ≤ 3*l*(5*r)^2 := Thin.tube_card hr hl hv i (u i)
      omega))
  rw [card_univ,Fintype.card_fin] at hb
  have hb' : (V.card : ℝ) ≤ 3*(2*(3*(l:ℝ)*(5*r)^2)) := by exact_mod_cast hb
  exact hb'.trans_eq (by ring)

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
