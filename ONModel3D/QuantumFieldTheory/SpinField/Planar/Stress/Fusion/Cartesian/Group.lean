module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold.Limit

/-!
# Sorting a finite magnetic word into positive and negative charges

A Boolean assignment specifies one charge for each exterior slot.
The two ordered lists retain the same total length and contain each
occurrence exactly once.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian

open Critical Critical.Interaction Scaling.Collision NonGaussian Filter
open QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Ring (spinUnit)
open NonGaussian.Harmonic.Spatial (point index)
open Fusion.Charge (mode mode_eq continuous_mode reading Channel representative_limit)
open scoped Topology ComplexConjugate


variable {I J : Type} {n : ℕ}

def group (x : Fin n → I) (b : Fin n → Bool) (t : Bool) : List I :=
  tags t (List.ofFn fun i => (b i, x i))

private theorem tags_map (f : I → J) (t : Bool) (L : List (Bool × I)) :
    tags t (L.map fun p => (p.1, f p.2)) = (tags t L).map f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rcases a with ⟨b, i⟩
    simp only [List.map_cons, Terminal.tags_cons, ih]
    split <;> rfl

theorem group_map (f : I → J) (x : Fin n → I) (b : Fin n → Bool) (t : Bool) :
    group (f ∘ x) b t = (group x b t).map f := by
  rw [group, group, ← tags_map, List.map_ofFn]
  rfl

theorem length_group (x : Fin n → I) (b : Fin n → Bool) (t : Bool) :
    (group x b t).length + (group x b (!t)).length = n := by
  have ht := Terminal.tags_length_add (List.ofFn fun i => (b i, x i))
  rw [List.length_ofFn] at ht
  cases t
  · rw [add_comm]
    exact ht
  · exact ht

private theorem tags_perm (L : List (Bool × I)) :
    (L.map Prod.snd).Perm (tags true L ++ tags false L) := by
  induction L with
  | nil => exact .refl _
  | cons a L ih =>
    rcases a with ⟨(_ | _), i⟩ <;> simp only [List.map_cons, Terminal.tags_cons,
      Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, List.cons_append]
    · exact (ih.cons _).trans List.perm_middle.symm
    · exact ih.cons _

theorem group_perm (x : Fin n → I) (b : Fin n → Bool) (t : Bool) :
    (List.ofFn x).Perm (group x b t ++ group x b (!t)) := by
  have h := tags_perm (List.ofFn fun i => (b i, x i))
  rw [List.map_ofFn] at h
  cases t
  · exact h.trans List.perm_append_comm
  · exact h

theorem group_nodup {x : Fin n → I} {i : I} (hx : Function.Injective (Fin.cons i x))
    (b : Fin n → Bool) (t : Bool) :
    (i :: (group x b t ++ group x b (!t))).Nodup := by
  have hh := List.nodup_ofFn.mpr hx
  rw [List.ofFn_cons] at hh
  exact ((group_perm x b t).cons i).nodup_iff.mp hh

/-- The product of the individual charge modes before taking expectations. -/
def modes (t : Bool) (p : List Site) (σ : SpinConfiguration 2) : ℂ :=
  (p.map (fun i => mode t (σ i))).prod

private theorem tagged_product (L : List (Bool × Site)) (σ : SpinConfiguration 2) :
    (L.map fun p => mode p.1 (σ p.2)).prod =
      modes true (tags true L) σ * modes false (tags false L) σ := by
  induction L with
  | nil => simp [modes, tags]
  | cons a L ih =>
    rcases a with ⟨(_ | _), i⟩ <;>
      simp only [List.map_cons, List.prod_cons, ih, Terminal.tags_cons, Bool.true_eq_false,
        Bool.false_eq_true, ite_false, ite_true, modes] <;> ring

theorem mode_product (x : Fin n → Site) (b : Fin n → Bool) (t : Bool)
    (σ : SpinConfiguration 2) :
    (∏ j, mode (b j) (σ (x j))) =
      modes t (group x b t) σ * modes (!t) (group x b (!t)) σ := by
  have ht := tagged_product (List.ofFn fun i => (b i, x i)) σ
  rw [List.map_ofFn, List.prod_ofFn] at ht
  cases t
  · rw [mul_comm]
    exact ht
  · exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian
end
