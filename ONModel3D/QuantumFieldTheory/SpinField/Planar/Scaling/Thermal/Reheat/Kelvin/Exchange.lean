module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Permutation
import Mathlib.Data.Fin.Tuple.Basic

/-! Descending the denominator identity. A fresh pair contributes
the same two positive factors on both sides of a transposition.
No short-distance limit or scaling hypothesis enters this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Reheat.Reconstruction (ends)
open FirstZero.Ball (Away)

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C r : ℝ} {m : ℕ}
  {X : Config 2 (m+m)} {x y : Point 2}

def flip (i j : Fin m) : Equiv.Perm (Fin (m+m)) :=
  Equiv.swap (i.natAdd m) (j.natAdd m)

def Exchange (P : FieldLaw 2) (m : ℕ) (r : ℝ) : Prop :=
  ∀ (X : Config 2 (m+m)) (i j : Fin m), Function.Injective X → Away X →
    product P (r • X) * product P (X ∘ flip i j) =
      product P X * product P (r • (X ∘ flip i j))

theorem Stable.exchange (h : Stable P m r) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hP : P ∈ family S) (hm : 1 ≤ m) (hr : 0 < r) : Exchange P m r := by
  intro X i j hi hz
  refine h.cross hS hg hη hc hC hP hm hr ?_ hi hz
  funext k
  by_cases h₁ : k = i.natAdd m
  · simp only [Function.comp_apply,flip,ends,h₁,Equiv.swap_apply_left,Fin.append_right]
  by_cases h₂ : k = j.natAdd m
  · simp only [Function.comp_apply,flip,ends,h₂,Equiv.swap_apply_right,Fin.append_right]
  simp only [Function.comp_apply,flip,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

private def adjoin (X : Config 2 (m+m)) (x y : Point 2) : Config 2 (m+1+(m+1)) :=
  Fin.append (Fin.cons x (fun i : Fin m => X (i.castAdd m)))
    (Fin.cons y (fun i : Fin m => X (i.natAdd m)))

private theorem fresh (hi : Function.Injective X) (hz : Away X) :
    ∃ x y : Point 2, Function.Injective (adjoin X x y) ∧ Away (adjoin X x y) ∧ x ≠ y := by
  obtain ⟨x,_,hx⟩ := Set.infinite_univ.exists_notMem_finite ((Set.finite_range X).insert 0)
  obtain ⟨y,_,hy⟩ := Set.infinite_univ.exists_notMem_finite (((Set.finite_range X).insert 0).insert x)
  simp only [Set.mem_insert_iff,Set.mem_range,not_or,not_exists] at hx hy
  have hd (i j : Fin m) : i.castAdd m ≠ j.natAdd m := by
    intro e
    have := congrArg Fin.val e
    change i.val = m + j.val at this
    omega
  refine ⟨x,y,Fin.append_injective_iff.mpr
    ⟨Fin.cons_injective_iff.mpr ⟨?_,hi.comp (Fin.castAdd_injective _ _)⟩,
      Fin.cons_injective_iff.mpr ⟨?_,hi.comp (Fin.natAdd_injective _ _)⟩,?_⟩,?_,Ne.symm hy.1⟩
  · exact fun ⟨i,he⟩ => hx.2 _ he
  · exact fun ⟨i,he⟩ => hy.2.2 _ he
  · intro i j
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases ?_ (fun l => ?_) j
      · exact Ne.symm hy.1
      exact Ne.symm (hx.2 (l.natAdd m))
    refine Fin.cases ?_ (fun l => ?_) j
    · exact hy.2.2 (k.castAdd m)
    exact hi.ne (hd k l)
  intro i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [adjoin,Fin.append_left]
    exact Fin.cases hx.1 (fun j => hz (j.castAdd m)) k
  rw [adjoin,Fin.append_right]
  exact Fin.cases hy.2.1 (fun j => hz (j.natAdd m)) k

private theorem factor (P : FieldLaw 2) (r : ℝ) (X : Config 2 (m+m)) (x y : Point 2) :
    product P (r • adjoin X x y) = pair P (r • x) (r • y) * product P (r • X) := by
  simp only [product,Fin.prod_univ_succ,Pi.smul_apply,adjoin,Fin.append_left,Fin.append_right,
    Fin.cons_zero,Fin.cons_succ]

private theorem swap (X : Config 2 (m+m)) (x y : Point 2) (i j : Fin m) :
    adjoin X x y ∘ flip i.succ j.succ = adjoin (X ∘ flip i j) x y := by
  have hl {n : ℕ} (a b k : Fin n) : flip a b (k.castAdd n) = k.castAdd n := by
    apply Equiv.swap_apply_of_ne_of_ne
    all_goals
      intro e
      have := congrArg Fin.val e
      simp only [Fin.val_castAdd,Fin.val_natAdd] at this
      omega
  have hr {n : ℕ} (a b k : Fin n) : flip a b (k.natAdd n) = (Equiv.swap a b k).natAdd n :=
    (Fin.natAdd_injective _ _).swap_apply _ _ _
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · simp only [Function.comp_apply,hl,adjoin,Fin.append_left]
  simp only [Function.comp_apply,hr,adjoin,Fin.append_right]
  refine Fin.cases ?_ (fun k => ?_) l
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm,Fin.cons_zero,Fin.cons_zero]
  simp only [(Fin.succ_injective _).swap_apply,Fin.cons_succ]

theorem Exchange.drop (h : Exchange P (m+1) r) (hS : IsRawField S) (hP : P ∈ family S)
    (hp : ∀ a > (0:ℝ), 0 < profile P a) (hr : 0 < r) : Exchange P m r := by
  intro X i j hi hz
  obtain ⟨x,y,h₁,h₂,he⟩ := fresh hi hz
  have h₃ := h _ i.succ j.succ h₁ h₂
  have hu (Z : Config 2 (m+m)) : product P (adjoin Z x y) = pair P x y * product P Z := by
    simpa only [one_smul] using factor P 1 Z x y
  have hn {a b : Point 2} (hab : a ≠ b) : 0 < pair P a b := by
    rw [pair_eq hS hP hab]
    exact hp _ (Collision.radius_pos (sub_ne_zero.mpr hab))
  rw [swap,factor,factor,hu,hu,mul_mul_mul_comm,mul_mul_mul_comm (pair P x y),
    mul_comm (pair P x y) (pair P (r • x) (r • y))] at h₃
  exact mul_left_cancel₀ (mul_pos (hn ((smul_right_injective _ hr.ne').ne he)) (hn he)).ne' h₃

theorem Exchange.restrict {n : ℕ} (h : Exchange P m r) (hS : IsRawField S)
    (hP : P ∈ family S) (hp : ∀ a > (0:ℝ), 0 < profile P a)
    (hr : 0 < r) (hn : n ≤ m) : Exchange P n r := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih (h.drop hS hP hp hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
end
