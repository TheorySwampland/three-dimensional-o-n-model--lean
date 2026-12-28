module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Projection
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-! Summation for an array of marks, its array of auxiliary positions,
and an optional extra endpoint. The endpoint has its own distribution,
so no factor of the ambient volume is lost for unused labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open Finset

variable {A I α : Type} [Fintype α] [DecidableEq I] {F : List I → ℝ}
    {c K : ℝ} {μ ν τ : α → ℝ} (P : α → I)

structure Sparse (μ : α → ℝ) (c : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  mass : (∑ x, μ x) ≤ 1
  atom : ∀ x, μ x ≤ c

def Cheap (P : α → I) (F : List I → ℝ) (c K : ℝ) :=
  ∀ k : ℕ, k ≤ 4 → c^k * (∑ z : Fin k → α, F (List.ofFn (P ∘ z))) ≤ K

section
variable [Fintype A] [DecidableEq A]

theorem with_endpoint {w : A → α → ℝ} (hw : ∀ a, Sparse (w a) c)
    (ht : Sparse τ c) (hF : ∀ L, 0 ≤ F L) (L : List A) (hL : L.Nodup)
    (hk : 0 ≤ K) (h : Cheap P F c K) :
    (∑ d, τ d * ∑ f, volume w f * hull F (L.map (P ∘ f) ++ [P d])) ≤
      (L.length+1).factorial * (5*K) := by
  let v : Option A → α → ℝ
    | none => τ
    | some i => w i
  let T := L.map some ++ [none]
  have hv (a : Option A) : Sparse (v a) c := by
    cases a with
    | none => exact ht
    | some i => exact hw i
  have hT : T.Nodup := by
    refine List.nodup_append.mpr ⟨hL.map (Option.some_injective _),by simp,?_⟩
    intro x hx y hy hxy
    obtain rfl := List.mem_singleton.mp hy
    subst x
    simp at hx
  have h' := project_hull (w := v) (fun a => (hv a).nonneg) (fun a => (hv a).mass)
    (fun a => (hv a).atom) P hF T hT hk h
  let e := Equiv.piOptionEquivProd (α := A) (β := fun _ => α)
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type] at h'
  have htl : T.length = L.length+1 := by simp [T]
  rw [htl] at h'
  refine le_trans (le_of_eq ?_) h'
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [volume,volume,Fintype.prod_option]
  simp only [T,List.map_append,List.map_map,List.map_cons,List.map_nil,mul_assoc]
  rfl

end

def twoLists (m : ℕ) : List (Fin m ⊕ Fin m) :=
  List.ofFn (fun i : Fin m => Sum.inl i) ++ List.ofFn (fun i : Fin m => Sum.inr i)

theorem twoLists_nodup (m : ℕ) : (twoLists m).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_ofFn_ofInjective Sum.inl_injective,
    List.nodup_ofFn_ofInjective Sum.inr_injective,?_⟩
  intro x hx y hy hxy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  cases hxy

theorem twoLists_length (m : ℕ) : (twoLists m).length = m + m := by
  simp [twoLists]

variable {m : ℕ}

def joined (x u : Fin m → α) := List.ofFn (P ∘ x) ++ List.ofFn (P ∘ u)

def mass (μ ν : α → ℝ) (x u : Fin m → α) := (∏ i, μ (x i)) * ∏ i, ν (u i)

omit [Fintype α] in
theorem mass_nonneg (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) (x u : Fin m → α) :
    0 ≤ mass μ ν x u :=
  mul_nonneg (prod_nonneg fun _ _ => hμ _) (prod_nonneg fun _ _ => hν _)

omit [DecidableEq I] in
theorem join_sum (m : ℕ) (μ ν : α → ℝ) (F : List I → ℝ) :
    (∑ f : Fin m ⊕ Fin m → α, volume (Sum.elim (fun _ => μ) (fun _ => ν)) f *
      F ((twoLists m).map (P ∘ f))) =
      ∑ x : Fin m → α, ∑ u, mass μ ν x u * F (joined P x u) := by
  let e := Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) α
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  rw [volume,Fintype.prod_sum_type,twoLists,List.map_append,List.map_ofFn,List.map_ofFn]
  rfl

theorem pair_sum (m : ℕ) (hμ : Sparse μ c) (hν : Sparse ν c)
    (hF : ∀ L, 0 ≤ F L) (hk : 0 ≤ K) (h : Cheap P F c K) :
    (∑ x : Fin m → α, ∑ u, mass μ ν x u * hull F (joined P x u)) ≤
      (m+m).factorial * (5*K) := by
  let w : Fin m ⊕ Fin m → α → ℝ := Sum.elim (fun _ => μ) (fun _ => ν)
  have hw (a) : Sparse (w a) c := by cases a <;> [exact hμ;exact hν]
  rw [← join_sum P m μ ν (hull F),← twoLists_length m]
  exact project_hull (w := w) (fun a => (hw a).nonneg) (fun a => (hw a).mass)
    (fun a => (hw a).atom) P hF _ (twoLists_nodup m) hk h

theorem triple_sum (m : ℕ) (hμ : Sparse μ c) (hν : Sparse ν c) (ht : Sparse τ c)
    (hF : ∀ L, 0 ≤ F L) (hk : 0 ≤ K) (h : Cheap P F c K) :
    (∑ d, τ d * ∑ x : Fin m → α, ∑ u, mass μ ν x u * hull F (joined P x u ++ [P d])) ≤
      (m+m+1).factorial * (5*K) := by
  let w : Fin m ⊕ Fin m → α → ℝ := Sum.elim (fun _ => μ) (fun _ => ν)
  have hw (a) : Sparse (w a) c := by cases a <;> [exact hμ;exact hν]
  have he := with_endpoint P hw ht hF _ (twoLists_nodup m) hk h
  rw [twoLists_length] at he
  refine le_trans (le_of_eq ?_) he
  exact sum_congr rfl fun d _ => congrArg (τ d * ·) (join_sum P m μ ν
    (fun Z => hull F (Z ++ [P d]))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
