module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Removal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Lift
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Pair

/-! A pair prependion in any ordered charge word. The exclusion of
the diagonal is at the level of the old slots. The map into lattice
sites can still identify any subset of these slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse

open Critical Critical.Interaction Collision NonGaussian QFTInfra.Foundation Reflect
open Stress.Fusion.Cartesian (group group_map group_perm)

variable {ν : State} {n : ℕ} {t C : ℝ} {f : Point 2 → Site}
    {x : Config 2 n} {a b : Point 2}

def pair (K : Kernel 2) (a b : Point 2) := 2 * K 2 ![0,0] ![a,b]

def prepend {α : Type} (a b : α) (x : Fin n → α) : Fin (n+2) → α := Fin.cons a (Fin.cons b x)

def extend (s : Fin n → Bool) := prepend true false s

theorem plus_minus (s : Fin n → Bool) (i j : Fin n) (hi : i ∈ plus s) (hj : j ∈ minus s) :
    i ≠ j := by
  have h : (plus s ++ minus s).Nodup :=
    (group_perm id s true).nodup_iff.mp (List.nodup_ofFn.mpr Function.injective_id)
  rintro rfl
  exact (List.nodup_append.mp h).2.2 _ hi _ hj rfl

private theorem cons_group {α : Type} (x : Fin n → α) (s : Fin n → Bool)
    (a : α) (p t : Bool) :
    group (Fin.cons a x) (Fin.cons p s) t =
      if p = t then a :: group x s t else group x s t := by
  simp only [group, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Terminal.tags_cons]

theorem prepend_map {α β : Type} (f : α → β) (a b : α) (x : Fin n → α) :
    f ∘ prepend a b x = prepend (f a) (f b) (f ∘ x) := by
  funext i
  unfold prepend
  cases i using Fin.cases
  · rfl
  case succ i => cases i using Fin.cases <;> rfl

variable (hν : IsFreeBoundaryState betaChi ν)

include hν

theorem pair_scaled (a b : Point 2) :
    pair (scaled ν t f) a b = edge ν t (f a) (f b) := by
  have he : f ∘ (![a,b] : Config 2 2) = ![f a, f b] := by
    funext i
    fin_cases i <;> rfl
  erw [pair, scaled, edge, he, Magnetic.pair_formula hν]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  erw [ite_eq_left rfl]
  ring

theorem channel_word (s : Fin n → Bool) (x : Config 2 n) :
    channel (scaled ν t f) s x =
      word ν t ((plus s).map (f ∘ x)) ((minus s).map (f ∘ x)) := by
  rw [channel_eq hν, word, List.length_map, List.length_map, count s]

theorem prepend_word (s : Fin n → Bool) (x : Config 2 n) (a b : Point 2) :
    channel (scaled ν t f) (extend s) (prepend a b x) =
      word ν t (f a :: (plus s).map (f ∘ x)) (f b :: (minus s).map (f ∘ x)) := by
  simp only [channel_word hν, plus, minus, ← group_map, Function.comp_id, prepend_map]
  simp only [extend, prepend, cons_group, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]

theorem lattice (ht : 0 ≤ t) (hC : 0 ≤ C) (s : Fin n → Bool)
    (ha : ∀ i, pair (scaled ν t f) a (x i) ≤ C)
    (hb : ∀ i, pair (scaled ν t f) b (x i) ≤ C)
    (hx : ∀ i j, i ≠ j → pair (scaled ν t f) (x i) (x j) ≤ C) :
    |channel (scaled ν t f) (extend s) (prepend a b x) -
      pair (scaled ν t f) a b * channel (scaled ν t f) s x| ≤
        cost C (plus s).length (minus s).length := by
  simp only [pair_scaled hν] at ha hb hx
  rw [prepend_word hν, pair_scaled hν, channel_word hν]
  have hc := remainder hν ht hC (P := (plus s).map (f ∘ x)) (N := (minus s).map (f ∘ x))
    (a := f a) (b := f b)
  rw [List.length_map, List.length_map] at hc
  apply hc
  · rintro _ hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact ha i
  · rintro _ hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact hb i
  rintro _ hp y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  simp only [List.mem_cons] at hy
  rcases hy with rfl | rfl | hy
  · rw [symmetric hν]
    exact ha i
  · rw [symmetric hν]
    exact hb i
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  exact hx i j (plus_minus s i j hi hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse
end
