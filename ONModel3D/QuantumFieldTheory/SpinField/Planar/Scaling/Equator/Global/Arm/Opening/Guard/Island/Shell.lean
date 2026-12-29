module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # A roof over a finite planar set

The height above the layer plus the distance of the planar part from the
set changes by at most one along a bond. Its level sets separate the set
from the far sites in the upper half of the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open StatisticalMechanics UniqueCFT.Entropy
open Plane (layer place)
open Prior (flat Step Adjacent Cut Sheet.Covered Sheet.Graph Sheet.Graph.upright)
open scoped Classical

variable {X M : Finset Sweep.Site} {n : ℕ} {ρ K p q p' q' : ℝ} {x y : Site} {i : Sweep.Site}

/-- Distance to the set X in the sum of the two planar coordinates. -/
def depth (X : Finset Sweep.Site) (p q : ℝ) : ℝ :=
  if h : X.Nonempty then X.inf' h fun i => |p - i 0| + |q - i 1| else 0

theorem depth_le (hi : i ∈ X) : depth X p q ≤ |p - i 0| + |q - i 1| := by
  rw [depth,dite_eq_left ⟨i,hi⟩]
  exact Finset.inf'_le _ hi

theorem depth_attained (hX : X.Nonempty) : ∃ i ∈ X, depth X p q = |p - i 0| + |q - i 1| := by
  rw [depth,dite_eq_left hX]
  exact Finset.exists_mem_eq_inf' hX _

theorem depth_nonneg (X : Finset Sweep.Site) (p q : ℝ) : 0 ≤ depth X p q := by
  rcases X.eq_empty_or_nonempty with h|h
  · simp [depth,h]
  obtain ⟨i,_,he⟩ := depth_attained (p := p) (q := q) h
  rw [he]
  positivity

private theorem depth_sub (X : Finset Sweep.Site) (p q p' q' : ℝ) :
    depth X p q - depth X p' q' ≤ |p - p'| + |q - q'| := by
  rcases X.eq_empty_or_nonempty with h|h
  · simp only [depth,h,Finset.not_nonempty_empty,dite_false,sub_self]
    positivity
  obtain ⟨i,hi,he⟩ := depth_attained (p := p') (q := q') h
  have h₁ := depth_le (p := p) (q := q) hi
  have h₂ := abs_sub_le p p' (i 0)
  have h₃ := abs_sub_le q q' (i 1)
  rw [he]
  linarith only [h₁,h₂,h₃]

theorem depth_lipschitz (X : Finset Sweep.Site) (p q p' q' : ℝ) :
    |depth X p q - depth X p' q'| ≤ |p - p'| + |q - q'| := by
  refine abs_le.mpr ⟨?_,depth_sub X p q p' q'⟩
  have h := depth_sub X p' q' p q
  rw [abs_sub_comm p',abs_sub_comm q'] at h
  linarith only [h]

/-- Height plus planar distance to X. -/
def rise (X : Finset Sweep.Site) (x : Site) : ℝ := depth X (x 1) (x 2) + x 0

theorem rise_place (X : Finset Sweep.Site) (i : Sweep.Site) :
    rise X (place i) = depth X (i 0) (i 1) := by
  simp [rise,place]

theorem rise_zero (hi : i ∈ X) : rise X (place i) = 0 := by
  rw [rise_place]
  refine le_antisymm ((depth_le hi).trans_eq (by simp)) (depth_nonneg _ _ _)

theorem rise_step (h : Adjacent x y) : |rise X x - rise X y| ≤ 1 := by
  have hh (x y : Site) (k : Fin 3) (h : y = x + Pi.single k 1) : |rise X x - rise X y| ≤ 1 := by
    have hd := depth_lipschitz X (x 1) (x 2) (y 1) (y 2)
    unfold rise
    subst h
    fin_cases k
    · simp
    · simp at hd ⊢
      exact hd
    simp at hd ⊢
    exact hd
  obtain ⟨k,h|h⟩ := h
  · exact hh x y k h
  rw [abs_sub_comm]
  exact hh y x k h

/-- Sites above the layer close to one level of the height function. -/
def shell (n : ℕ) (X : Finset Sweep.Site) (ρ : ℝ) : Finset Site :=
  (box n).filter fun x => 1 ≤ x 0 ∧ |rise X x - ρ| ≤ 1

theorem mem_shell : x ∈ shell n X ρ ↔ x ∈ box n ∧ 1 ≤ x 0 ∧ |rise X x - ρ| ≤ 1 := by
  simp [shell]

private theorem low {Z : Finset Sweep.Site} (hz : ∀ i ∈ layer n, |rise X (place i) - ρ| ≤ 1 → i ∈ Z)
    (h : Relation.ReflTransGen (Step n (flat Z ∪ shell n X ρ)) x y) (hx : rise X x ≤ ρ) :
    rise X y ≤ ρ := by
  induction h with
  | refl => exact hx
  | @tail u v _ hs ih =>
    obtain ⟨_,⟨hb,h₀,hn⟩,ha⟩ := hs
    by_contra! hh
    have hd := abs_le.mp (rise_step (X := X) ha)
    have hr : |rise X v - ρ| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hh],by linarith only [hd.1,ih]⟩
    refine hn (Finset.mem_union.mpr ?_)
    rcases h₀.eq_or_lt with h₁|h₁
    · left
      have he := lift h₁.symm
      rw [← he] at hr hb ⊢
      exact place_mem.mpr (hz _ (place_box.mp hb) hr)
    exact Or.inr (mem_shell.mpr ⟨hb,h₁,hr⟩)

/-- The roof separates X from the unread sites once the record contains all
planar sites near X. -/
theorem roof (hM : M ⊆ layer n) (hx : X ⊆ layer n \ M) (hρ : 2 ≤ ρ)
    (h : ∀ i ∈ layer n, ∀ j ∈ X, |(i 0 : ℝ) - j 0| + |(i 1 : ℝ) - j 1| ≤ 2*ρ → i ∈ M ∪ X) :
    Cut n M X (layer n \ (M ∪ X)) (shell n X ρ) where
  left := (Finset.subset_sdiff.mp hx).2.symm
  right := Finset.disjoint_sdiff.mono_left Finset.subset_union_left
  apart := Finset.disjoint_sdiff.mono_left Finset.subset_union_right
  cover := Finset.union_sdiff_of_subset
    (Finset.union_subset hM (hx.trans Finset.sdiff_subset))
  inside := Finset.filter_subset _ _
  positive := fun t ht => (mem_shell.mp ht).2.1
  separates := by
    intro a ha b hb hp
    have hne : X.Nonempty := ⟨a,ha⟩
    have hz : ∀ i ∈ layer n, |rise X (place i) - ρ| ≤ 1 → i ∈ M := fun i hi hr => by
      have hr' := abs_le.mp hr
      rw [rise_place] at hr'
      obtain ⟨j,hj,he⟩ := depth_attained (p := i 0) (q := i 1) hne
      refine (Finset.mem_union.mp (h i hi j hj ?_)).resolve_right fun hi' => ?_
      · rw [← he]
        linarith only [hr'.2,hρ]
      have h₀ := rise_zero hi'
      rw [rise_place] at h₀
      linarith only [h₀,hr'.1,hρ]
    have hl := low hz hp (by rw [rise_zero ha]; linarith only [hρ])
    obtain ⟨hb,hb'⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨j,hj,he⟩ := depth_attained (p := b 0) (q := b 1) hne
    refine hb' (h b hb j hj ?_)
    rw [rise_place,he] at hl
    linarith only [hl,hρ]

/-- Planar sites and the roof lie in the neighbourhood of two graphs. -/
theorem sheets {J : Finset Site} (h : ∀ x ∈ J, x 0 = 0 ∨ x ∈ shell n X ρ) : Sheet.Covered 2 1 J := by
  let u : Prior.Sheet.Graph 1 := .upright (fun _ _ => 0) (fun _ _ _ _ => by simp; positivity)
  let v : Prior.Sheet.Graph 1 := .upright (fun p q => ρ - depth X p q) (fun p q p' q' => by
    rw [one_mul,sub_sub_sub_cancel_left,abs_sub_comm]
    exact depth_lipschitz X p q p' q')
  refine ⟨![u,v],fun x hx => ?_⟩
  rcases h x hx with h|h
  · refine ⟨0,Prior.Sheet.Graph.near_upright.mpr ?_⟩
    simp [h]
  refine ⟨1,Prior.Sheet.Graph.near_upright.mpr ?_⟩
  refine (congrArg abs ?_).trans_le (mem_shell.mp h).2.2
  unfold rise
  ring

theorem planar_le (x y : Site) : |(x 1 : ℝ) - y 1| + |(x 2 : ℝ) - y 2| ≤ 2*‖x - y‖ := by
  linarith only [coordinate_le x y 1,coordinate_le x y 2]

theorem shell_inner (hx : x ∈ shell n X ρ) (hi : i ∈ X) : ρ - 1 ≤ 3*‖x - place i‖ := by
  obtain ⟨_,_,h⟩ := mem_shell.mp hx
  have h₁ := depth_le (p := x 1) (q := x 2) hi
  have h₂ : |(x 1 : ℝ) - i 0| + |(x 2 : ℝ) - i 1| ≤ 2*‖x - place i‖ := planar_le x (place i)
  have h₃ := (le_abs_self _).trans (coordinate_le x (place i) 0)
  have h₄ := (abs_le.mp h).1
  have h₅ : ((place i 0 : ℤ) : ℝ) = 0 := Int.cast_zero
  rw [h₅,sub_zero] at h₃
  unfold rise at h₄
  linarith only [h₁,h₂,h₃,h₄]

theorem shell_outer (hx : x ∈ shell n X ρ) (hi : 2*ρ ≤ depth X (i 0) (i 1)) :
    ρ ≤ 2*‖x - place i‖ := by
  obtain ⟨_,h₀,h⟩ := mem_shell.mp hx
  have h₁ := (abs_le.mp (depth_lipschitz X (x 1) (x 2) (i 0) (i 1))).1
  have h₂ : |(x 1 : ℝ) - i 0| + |(x 2 : ℝ) - i 1| ≤ 2*‖x - place i‖ := planar_le x (place i)
  have h₄ := (abs_le.mp h).2
  have h₅ : (1:ℝ) ≤ x 0 := by exact_mod_cast h₀
  unfold rise at h₄
  linarith only [hi,h₁,h₂,h₄,h₅]

theorem shell_bounded (hX : X.Nonempty) (hK : ∀ i ∈ X, ‖place i‖ ≤ K) (hx : x ∈ shell n X ρ) :
    ‖x‖ ≤ K + ρ + 1 := by
  obtain ⟨_,h₀,h⟩ := mem_shell.mp hx
  obtain ⟨i,hi,he⟩ := depth_attained (p := x 1) (q := x 2) hX
  have h₄ := (abs_le.mp h).2
  have h₅ : (1:ℝ) ≤ x 0 := by exact_mod_cast h₀
  have hd := depth_nonneg X (x 1) (x 2)
  unfold rise at h₄
  rw [he] at h₄ hd
  have h₁ := abs_nonneg ((x 1 : ℝ) - i 0)
  have h₂ := abs_nonneg ((x 2 : ℝ) - i 1)
  have hn : ‖x - place i‖ ≤ ρ + 1 := by
    refine (pi_norm_le_iff_of_nonneg (by linarith only [h₄,h₅,hd])).mpr fun k => ?_
    rw [Pi.sub_apply,Int.norm_eq_abs,Int.cast_sub]
    fin_cases k
    · simp only [place,Matrix.cons_val_zero,Fin.zero_eta,Int.cast_zero,sub_zero]
      rw [abs_of_nonneg (by linarith only [h₅])]
      linarith only [h₄,hd]
    · simp only [place,Matrix.cons_val_one,Matrix.cons_val_zero,Fin.mk_one]
      linarith only [h₄,h₂,h₅]
    simp only [place,Matrix.cons_val,Fin.reduceFinMk]
    linarith only [h₄,h₁,h₅]
  linarith only [hn,hK i hi,norm_sub_norm_le x (place i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
