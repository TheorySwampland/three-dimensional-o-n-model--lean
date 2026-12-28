module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Separated

/-! Place a short dipole at each separated centre. The dipoles
all point in the same coordinate direction. Only the between-centre
distances are used to choose the ordinary cross weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

open NonGaussian StatisticalMechanics
open PhaseDiagram.Decay (axis)
open PhaseDiagram.Decay.Growth (Leg centre radius_axis radius_comm radius_triangle
  radius_le_iff radius_zero radius_neg)
open PhaseDiagram.Decay.Growth.Leg (fix aux)
open Charge.Tail (radius radius_sub)

variable {d l j s m : ℕ} {x : Fin m → Site} {F : Finset Site} {o : Site}

def place (x : Fin m → Site) (d : ℕ) : Label m → Site
  | .fix i => x i
  | .aux i => x i + axis d
  | .free e => nomatch e

def index : Label m → Fin m
  | .fix i => i
  | .aux i => i
  | .free e => nomatch e

theorem offset (x : Fin m → Site) (d : ℕ) (a : Label m) :
    radius (place x d a - x (index a)) ≤ d := by
  cases a with
  | fix i => simp [place,index]
  | aux i => simp [place,index]
  | free e => exact e.elim

theorem different {a b : Label m} (hab : centre a ≠ centre b) : index a ≠ index b := by
  have he (c : Label m) : centre c = Sum.inl (index c) := by
    cases c with
    | fix _ => rfl
    | aux _ => rfl
    | free e => exact e.elim
  rw [he,he] at hab
  exact fun e => hab (congrArg Sum.inl e)

theorem cross_distance (hs : ∀ i j, i ≠ j → l ≤ radius (x i - x j)) (hd : 4*d ≤ l)
    {a b : Label m} (hab : centre a ≠ centre b) :
    l/2 ≤ radius (place x d a - place x d b) := by
  have ht := hs _ _ (different hab)
  have hx := offset x d a
  rw [radius_comm] at hx
  have hy := offset x d b
  have h₁ := radius_triangle (x (index a)) (place x d a) (x (index b))
  have h₂ := radius_triangle (place x d a) (place x d b) (x (index b))
  omega

theorem distance (hs : ∀ i j, i ≠ j → l ≤ radius (x i - x j)) (hd : 4*d ≤ l)
    (a b : Label m) (hab : a ≠ b) :
    d ≤ radius (place x d a - place x d b) := by
  by_cases hc : centre a = centre b
  · cases a with
    | free e => exact e.elim
    | fix i =>
      cases b with
      | free e => exact e.elim
      | fix j => exact (hab (congrArg fix (Sum.inl.inj hc))).elim
      | aux j =>
        have he : i = j := Sum.inl.inj hc
        subst j
        rw [radius_comm]
        simp [place]
    | aux i =>
      cases b with
      | free e => exact e.elim
      | aux j => exact (hab (congrArg aux (Sum.inl.inj hc))).elim
      | fix j =>
        have he : i = j := Sum.inl.inj hc
        subst j
        simp [place]
  exact (show d ≤ l/2 by omega).trans (cross_distance hs hd hc)

theorem max_distance (hf : Four.Fits F o j) (hx : ∀ i, x i ∈ F) (i k : Fin m) :
    radius (x i - x k) ≤ 6 * 2^j := by
  rw [radius_le_iff]
  intro a
  have h₁ := Encounter.mem_cube.mp (hf (hx i)) a
  have h₂ := Encounter.mem_cube.mp (hf (hx k)) a
  rw [Pi.sub_apply]
  omega

theorem tuple_distance {a b c d : Site} (h : Trail.Spaced l {a,b,c,d}) :
    ∀ i j : Fin 4, i ≠ j → l ≤ radius (![a,b,c,d] i - ![a,b,c,d] j) := by
  let x := ![a,b,c,d]
  have hu : Function.Injective x := by
    have hn := h.1
    simp only [Multiset.insert_eq_cons,Multiset.nodup_cons,Multiset.mem_cons,
      Multiset.mem_singleton,Multiset.nodup_singleton,not_or] at hn
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [x] at he ⊢ <;> grind
  have hm (i : Fin 4) : x i ∈ ({a,b,c,d} : Multiset Site) := by
    fin_cases i <;> simp [x]
  intro i j hij
  have he := h.2 _ (hm i) _ (hm j) (hu.ne hij)
  rw [← radius_sub] at he
  exact Nat.cast_le.mp he

theorem tuple_mem {a b c d : Site} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F) :
    ∀ i : Fin 4, ![a,b,c,d] i ∈ F := by
  intro i
  fin_cases i <;> assumption

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
end
