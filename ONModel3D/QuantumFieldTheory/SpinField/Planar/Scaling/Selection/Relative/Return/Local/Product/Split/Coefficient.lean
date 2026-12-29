module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Formal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Tail
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Tail
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Product

/-! A grouped coefficient is a finite sum of ordinary products.
The choices depend on the degree and the list of slots alone. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading.Orbit.Insertion.Variation (covariance)
open Meet.Restart.Layer (shiftMap shiftMap_zero unitTest)
open Letter.Packet.Field
open MvPowerSeries Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "Degree" => Fin r →₀ ℕ
local notation "T" => s.dynamics.T s.dynamics.potential

theorem splitError_term {I : Type*} (J : List I) (f : Test) (g : I → Test) (x : I → Site)
    (d : Degree) :
    term d (splitError s J f g x) =
      ∑ a ∈ antidiagonal d, ∑ b ∈ antidiagonal a.1,
        covariance T (term a.2 f) (term b.1 (groupedSeries s J g x)) b.2 := by
  have h (G : Test) : linear (shiftMap v.fixed v.homogeneous 0) G = G := by
    apply Series.ext
    intro c
    rw [term_linear, shiftMap_zero, one_apply_eq_self]
  have he := Pair.split_term s f (groupedSeries s J g x) 0 d
  simp only [Pair.splitError, h] at he
  simpa only [shiftMap_zero, one_apply_eq_self, splitError] using he

def choices {I : Type*} [DecidableEq I] : List I → Degree → List (I → Degree)
  | [], d => if d = 0 then [fun _ => 0] else []
  | i :: J, d => (antidiagonal d).toList.flatMap fun a =>
      (choices J a.2).map fun b => Function.update b i a.1

theorem choices_le {I : Type*} [DecidableEq I] (J : List I) {d : Degree}
    {b : I → Degree} (hb : b ∈ choices J d) (j : I) (hj : j ∈ J) : b j ≤ d := by
  induction J generalizing d b with
  | nil => simp at hj
  | cons i J ih =>
    simp only [choices, List.mem_flatMap, mem_toList, List.mem_map, HasAntidiagonal.mem_antidiagonal] at hb
    obtain ⟨a, ha, b, hb, rfl⟩ := hb
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact le_self_add.trans_eq ha
    · rw [Function.update_of_ne h]
      exact (ih hb (List.mem_cons.mp hj |>.resolve_left h)).trans
        (le_add_self.trans_eq ha)

private theorem sum_flatMap {U V : Type*} [AddMonoid V] (L : List U) (f : U → List V) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sum_map_toList {U V : Type*} [AddCommMonoid V] (D : Finset U) (f : U → V) :
    (D.toList.map f).sum = ∑ a ∈ D, f a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

theorem grouped_choices {I : Type*} [DecidableEq I] (J : List I) (hJ : J.Nodup)
    (g : I → Test) (x : I → Site) (d : Degree) :
    term d (groupedSeries s J g x) =
      ((choices J d).map fun a =>
        grouped v.estimates v.homogeneous J (fun i => term (a i) (g i)) x).sum := by
  induction J generalizing d with
  | nil =>
    change term d (embed (unitTest v.estimates)) =
      ((choices [] d).map fun _ => unitTest v.estimates).sum
    by_cases h : d = 0 <;> simp [choices, term_embed, h]
  | cons i J ih =>
    have hnod := List.nodup_cons.mp hJ
    rw [groupedSeries_cons, blend_term]
    simp only [choices, List.map_flatMap, sum_flatMap, List.map_map]
    rw [sum_map_toList]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [term_linear, ih hnod.2]
    let F := multiply (shiftMap v.fixed v.homogeneous (x i) (term a.1 (g i)))
    change F (List.sum _) = _
    rw [map_list_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    change F (grouped v.estimates v.homogeneous J (fun j => term (b j) (g j)) x) =
      times (shiftMap v.fixed v.homogeneous (x i) (term (Function.update b i a.1 i) (g i)))
        (grouped v.estimates v.homogeneous J (fun j => term (Function.update b i a.1 j) (g j)) x)
    rw [Function.update_self]
    apply congrArg F
    change product v.estimates (J.map _) = product v.estimates (J.map _)
    apply congrArg (product v.estimates)
    apply List.map_congr_left
    intro j hj
    have hji : j ≠ i := fun he => hnod.1 (he ▸ hj)
    simp only [Function.update_of_ne hji]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
