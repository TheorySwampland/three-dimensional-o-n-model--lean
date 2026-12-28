module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Form
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.OfFn

/-!
# Time ordering in the active coordinate plane

Use a stable order permutation. Strict time separation makes it the
unique compatible order, including on real segments of analytic paths.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Shear (projection Gap Regular)

variable {t j k : Fin 3} {γ η : ℝ} {n : ℕ} {x : Config 2 n}

abbrev Letter := Fin 2 × Point 2

def axisOrder (t : Fin 3) (x : Config 2 n) := Tuple.sort (fun i => x i t)

def arrange (l : Fin n → Fin 2) (x : Config 2 n) (e : Equiv.Perm (Fin n)) : List Letter :=
  List.ofFn fun i => (l (e i), x (e i))

def ordered (t : Fin 3) (l : Fin n → Fin 2) (x : Config 2 n) := arrange l x (axisOrder t x)

@[simp] theorem length_ordered (t : Fin 3) (l : Fin n → Fin 2) (x : Config 2 n) :
    (ordered t l x).length = n := List.length_ofFn

theorem monotone_axisOrder (t : Fin 3) (x : Config 2 n) :
    Monotone (fun i => x (axisOrder t x i) t) := Tuple.monotone_sort (fun i => x i t)

theorem axisOrder_eq {e : Equiv.Perm (Fin n)}
    (he : StrictMono fun i => x (e i) t) : axisOrder t x = e := by
  symm
  refine Tuple.eq_sort_iff.mpr ⟨he.monotone, ?_⟩
  intro i j _ h
  exact (congrArg e (he.injective h)).le

theorem time_apart (h : Separated t η x) {i m : Fin n} (hi : i < m) :
    η ≤ x (axisOrder t x m) t - x (axisOrder t x i) t := by
  have h' := h _ _ ((axisOrder t x).injective.ne hi.ne.symm)
  rwa [abs_of_nonneg (sub_nonneg.mpr (monotone_axisOrder t x hi.le))] at h'

structure Ahead (t j : Fin 3) (γ η : ℝ) (a b : Letter) : Prop where
  time : a.2 t < b.2 t
  far : η ≤ projection t j (b.2 - a.2)
  regular : γ * projection t j (b.2 - a.2) ≤ b.2 t - a.2 t

abbrev Ordered (t j : Fin 3) (γ η : ℝ) (p : List Letter) := p.Pairwise (Ahead t j γ η)

theorem Ahead.gap {a b : Letter} (ha : Ahead t j γ η a b) (hg : 0 ≤ γ) :
    γ * η ≤ b.2 t - a.2 t := (mul_le_mul_of_nonneg_left ha.far hg).trans ha.regular

theorem separated_of_gap (hx : Gap t j η x) (hy : Regular t j γ x)
    (hg : 0 ≤ γ) : Separated t (γ*η) x :=
  fun i k hik => (mul_le_mul_of_nonneg_left (hx i k hik) hg).trans (hy i k)

theorem ordered_of_gap (hx : Gap t j η x) (hy : Regular t j γ x)
    (hg : 0 < γ) (he : 0 < η) (l : Fin n → Fin 2) :
    Ordered t j γ η (ordered t l x) := by
  refine List.pairwise_ofFn.mpr fun i k hik => ?_
  let e := axisOrder t x
  have htime := time_apart (separated_of_gap hx hy hg.le) hik
  have hp : 0 < x (e k) t - x (e i) t := (mul_pos hg he).trans_le htime
  refine ⟨sub_pos.mp hp, hx (e k) (e i) (e.injective.ne hik.ne.symm), ?_⟩
  exact (hy (e k) (e i)).trans_eq (abs_of_pos hp)

theorem projection_swap (t j : Fin 3) (x y : Point 2) :
    projection t j (x-y) = projection t j (y-x) := by
  simp only [projection, Shear.length, Pi.sub_apply, sub_sq_comm (x t) (y t),
    sub_sq_comm (x j) (y j)]

private theorem list_coordinates {p : List Letter} (hn : p.length = n) :
    ∃ f : Fin n → Letter, List.ofFn f = p := by
  subst n
  exact ⟨p.get, List.ofFn_get p⟩

theorem coordinates_of_ordered {p : List Letter} (hn : p.length = n)
    (hp : Ordered t j γ η p) :
    ∃ (l : Fin n → Fin 2) (x : Config 2 n), ordered t l x = p ∧ Gap t j η x ∧ Regular t j γ x := by
  obtain ⟨f, rfl⟩ := list_coordinates hn
  let x := fun i => (f i).2
  let l := fun i => (f i).1
  have h : ∀ i k, i < k → Ahead t j γ η (f i) (f k) :=
    fun _ _ h => List.pairwise_ofFn.mp hp h
  have he : axisOrder t x = Equiv.refl _ :=
    axisOrder_eq (fun i k hik => (h i k hik).time)
  refine ⟨l, x, ?_, ?_, ?_⟩
  · rw [ordered, he]
    rfl
  · intro i k hik
    rcases lt_or_gt_of_ne hik with h₁ | h₁
    · rw [projection_swap]
      exact (h i k h₁).far
    exact (h k i h₁).far
  intro i k
  rcases lt_trichotomy i k with h₁ | h₁ | h₁
  · rw [projection_swap, abs_sub_comm]
    exact (h i k h₁).regular.trans (le_abs_self _)
  · simp [h₁, projection, Shear.length]
  exact (h k i h₁).regular.trans (le_abs_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
