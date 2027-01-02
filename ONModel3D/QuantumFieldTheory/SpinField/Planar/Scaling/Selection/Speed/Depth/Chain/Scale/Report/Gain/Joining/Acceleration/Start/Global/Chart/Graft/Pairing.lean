module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Graft.Path

/-! Pass the insertion through a product of siblings. Only the unique containing child, or the present gap when no such child exists, receives the new arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Graft

open Network Network.Flow
open Network.Flow.Mark.Tree
open Finset
open scoped Classical

variable {A B : ℝ} {s : Finset Item} {i j : Item} {p : Option Item} {C : Item → Prop}

set_option maxHeartbeats 900000

variable {ι X Y : Type} [CommMonoid X] [CommMonoid Y]
    {K : X → (ι → Y) → Prop} {H : X → (ι → Y) → Prop} {z : ι → Y}
    {x : Item → X} {v : ι → Item → Y}
local notation "t₀" => children A B s p
local notation "F₀" => product A B s x p
local notation "G₀" => (fun a => product A B s (v a) p)
local notation "J₀" => (fun a => product A B s (v a) p * insertAt A B s C (z a) p)
local notation "P₀" => (fun i => (¬C i → K (x i) (fun a => v a i)) ∧
  (C i → H (x i) (fun a => v a i)))

structure Pairing (K H : X → (ι → Y) → Prop) (z : ι → Y) : Prop where
  empty : K 1 (fun _ => 1)
  combine : ∀ {x y a b}, K x a → K y b → K (x*y) (fun i => a i*b i)
  activate : ∀ {x a}, K x a → H x (fun i => a i*z i)
  attach : ∀ {x y a b}, K x a → H y b → H (x*y) (fun i => a i*b i)

variable (h : Pairing K H z)
include h

theorem Pairing.product {t : Finset Item} (hy : ∀ i ∈ t, K (x i) (fun a => v a i)) :
    K (∏ i ∈ t, x i) (fun a => ∏ i ∈ t, v a i) := by
  induction t using Finset.induction_on with
  | empty => simp only [prod_empty]; exact h.empty
  | @insert i t hi ih =>
    simp only [prod_insert hi]
    exact h.combine (hy i (mem_insert_self ..)) (ih fun j hj => hy j (mem_insert_of_mem hj))

variable (h₀ : Path A B s C)
    (hx : ∀ i ∈ children A B s p, (¬C i → K (x i) (fun a => v a i)) ∧
      (C i → H (x i) (fun a => v a i)))

include h₀ hx

theorem Pairing.inside (ha : 1 ≤ A) (hb : 1 ≤ B) (hp : Old s p) (hc : covers C p) :
    H (F₀) (J₀) := by
  by_cases hi : position A B s C p
  · simp only [insertAt,ite_eq_left hi]
    refine h.activate (h.product fun i hh => (hx i hh).1 ?_)
    exact fun h' => (position_child hp hc).mp hi _ (mem_children.mp hh).1 h' (child_below hh)
  obtain ⟨j,hj,hj'⟩ := h₀.follow ha hb hp hc hi
  have ht : ∀ i ∈ (t₀).erase j, K (x i) (fun a => v a i) := by
    intro i hi
    obtain ⟨hne,hh⟩ := mem_erase.mp hi
    exact (hx i hh).1 fun he => hne (h₀.unique hh he hj hj')
  have hh := h.attach (h.product ht) ((hx j hj).2 hj')
  simp only [insertAt,ite_eq_right hi,mul_one,Network.Flow.Mark.Tree.product]
  simpa only [prod_erase_mul _ _ hj] using hh

theorem Pairing.outside (hc : ¬covers C p) : K (F₀) (J₀) := by
  have hn : ¬position A B s C p := by
    cases p with
    | none => exact (hc trivial).elim
    | some i => exact fun he => hc he.2.1
  simp only [insertAt,ite_eq_right hn,mul_one]
  exact h.product fun i hi => (hx i hi).1 (h₀.far hc hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Graft
end
