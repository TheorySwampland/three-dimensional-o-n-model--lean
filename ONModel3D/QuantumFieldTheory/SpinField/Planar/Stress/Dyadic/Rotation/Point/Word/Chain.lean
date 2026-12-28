module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Ordered products with one transfer in each gap

The two outside factors at a cut are kept separate. This permits
a reflection at the midpoint of a gap and an independent estimate
for heated magnetic insertions on a central subword.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open Filter Set
open scoped Topology

variable {α β M : Type*} [Monoid M]

def chain (A : α → M) (T : α → α → M) : List α → M
  | [] => 1
  | [a] => A a
  | a :: b :: q => A a * (T a b * chain A T (b :: q))

@[simp] theorem chain_nil (A : α → M) (T : α → α → M) : chain A T [] = 1 := rfl

@[simp] theorem chain_single (A : α → M) (T : α → α → M) (a : α) :
    chain A T [a] = A a := rfl

theorem chain_pair (A : α → M) (T : α → α → M) (a b : α) (q : List α) :
    chain A T (a :: b :: q) = A a * (T a b * chain A T (b :: q)) := rfl

theorem chain_join (A : α → M) (T : α → α → M) (p : List α) (a b : α) (q : List α) :
    chain A T (p ++ a :: b :: q) =
      chain A T (p ++ [a]) * (T a b * chain A T (b :: q)) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    cases p with
    | nil => simp only [List.cons_append, List.nil_append, chain_pair, chain_single, mul_assoc]
    | cons e p =>
      change A c * (T c e * chain A T ((e :: p) ++ a :: b :: q)) =
        (A c * (T c e * chain A T ((e :: p) ++ [a]))) * _
      rw [ih]
      simp only [mul_assoc]

theorem chain_map (A : β → M) (T : β → β → M) (f : α → β) (p : List α) :
    chain A T (p.map f) = chain (A ∘ f) (fun a b => T (f a) (f b)) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      change A (f a) * (T (f a) (f b) * chain A T ((b::p).map f)) = _
      rw [ih]
      rfl

theorem chain_congr {A B : α → M} {T S : α → α → M} {p : List α}
    (ha : ∀ i ∈ p, A i = B i) (ht : ∀ i ∈ p, ∀ j ∈ p, T i j = S i j) :
    chain A T p = chain B S p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have he := ha a List.mem_cons_self
    cases p with
    | nil => exact he
    | cons b p =>
      rw [chain_pair, chain_pair, he, ht a List.mem_cons_self b (by simp)]
      exact congrArg (fun z => B a * (S a b * z))
        (ih (fun i hi => ha i (List.mem_cons_of_mem _ hi))
          (fun i hi j hj => ht i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)))

theorem chain_star [StarMul M] (A : α → M) (T : α → α → M)
    (f : α → α) (ha : ∀ i, A (f i) = star (A i))
    (ht : ∀ i j, T (f j) (f i) = star (T i j)) (p : List α) :
    chain A T (p.reverse.map f) = star (chain A T p) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simpa only [List.reverse_singleton, List.map_singleton, chain_single] using ha a
    | cons b p =>
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.reverse_cons,
        List.map_append, List.map_singleton, List.append_assoc, List.cons_append, List.nil_append]
      rw [chain_join, chain_single, ha, ht]
      rw [List.reverse_cons, List.map_append, List.map_singleton] at ih
      rw [ih, chain_pair A T a b, star_mul, star_mul, mul_assoc]

theorem chain_compress (A : α → M) (T : α → α → M) (Q : M)
    {p : List α} (hp : p ≠ []) :
    Q * chain A (fun a b => Q * T a b * Q) p * Q =
      chain (fun a => Q * A a * Q) T p := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      rw [chain_pair, chain_pair, ← ih (by simp)]
      simp only [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
