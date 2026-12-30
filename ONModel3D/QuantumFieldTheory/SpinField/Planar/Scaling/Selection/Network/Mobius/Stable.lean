module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight.Legal
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The nesting of the branches near a limit of valid drawings. It does not
change in a neighborhood, and the balls of the branches keep apart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation Filter
open Diagram (Shape Data Branch first last center size Valid outer innerRadius BranchInside)
open Diagram.Weight (validClosure)
open scoped Topology

namespace Table

variable {A B : ℝ} {s : Shape} {x₀ : Data s}

theorem continuous_center (i : Diagram.Node s) : Continuous fun x : Data s => center x i := by
  cases i <;> simp only [center] <;> fun_prop

theorem continuous_size (B : ℝ) (i : Diagram.Node s) : Continuous fun x : Data s => size B x i := by
  cases i <;> simp only [size] <;> fun_prop

theorem continuous_distance (i j : Diagram.Node s) :
    Continuous fun x : Data s => radius (center x i - center x j) :=
  OrderedPhase.Flat.continuous_radius.comp ((continuous_center i).sub (continuous_center j))

theorem continuous_extent (B : ℝ) (i : Branch s) : Continuous fun x : Data s => extent B x i := by
  cases i with
  | inl i => exact continuous_size B (last (.inl i))
  | inr i => exact (continuous_size B (last (.inr i))).mul continuous_const

/-- On the closure of the valid drawings the nesting relation is decided
with the factor two. -/
theorem below_cases (hA : 2 ≤ A) (hB : A^2 < B) (hx : x₀ ∈ validClosure A B s) {i j : Branch s}
    (hij : i ≠ j) :
    (2*radius (center x₀ (first i) - center x₀ (first j)) ≤ size B x₀ (first j) ∧
        2*size B x₀ (last i) ≤ size B x₀ (first j)) ∨
      2*size B x₀ (first j) ≤ radius (center x₀ (first i) - center x₀ (first j)) ∨
      2*size B x₀ (first j) ≤ size B x₀ (last i) := by
  have hA₁ : 1 < A := by linarith only [hA]
  have hB₁ : 1 ≤ B := by nlinarith only [hA,hB]
  have hd := (continuous_distance (first i) (first j)).const_mul 2
  have hc : IsClosed {x : Data s |
      (2*radius (center x (first i) - center x (first j)) ≤ size B x (first j) ∧
        2*size B x (last i) ≤ size B x (first j)) ∨
      2*size B x (first j) ≤ radius (center x (first i) - center x (first j)) ∨
      2*size B x (first j) ≤ size B x (last i)} :=
    ((isClosed_le hd (continuous_size B _)).inter (isClosed_le
      ((continuous_size B _).const_mul 2) (continuous_size B _))).union
      ((isClosed_le ((continuous_size B _).const_mul 2) (continuous_distance _ _)).union
        (isClosed_le ((continuous_size B _).const_mul 2) (continuous_size B _)))
  refine closure_minimal (show {x : Data s | Valid A B x} ⊆ _ from fun x h => ?_) hc hx
  replace h : Valid A B x := h
  have hp (k : Diagram.Node s) : 0 < size B x k :=
    Diagram.positive (zero_lt_one.trans_le hB₁) x k
  have hin (k : Branch s) : 2*innerRadius A B x k ≤ size B x (first k) := by
    have h₁ : innerRadius A B x k ≤ size B x (first k) / A := by
      cases k with
      | inl k => exact div_nonneg (hp _).le (by linarith only [hA])
      | inr k => exact le_rfl
    have h₂ : size B x (first k) / A ≤ size B x (first k) / 2 :=
      div_le_div_of_nonneg_left (hp _).le two_pos hA
    linarith only [h₁,h₂]
  have hout (k : Branch s) : 2*size B x (last k) ≤ outer A B x k :=
    mul_le_mul_of_nonneg_right hA (hp _).le
  have hl (k : Branch s) := size_first_le hB₁ x k
  have hr := radius_nonneg (center x (first i) - center x (first j))
  rcases h.separated_cover hA₁ hB hij with h₁ | h₁ | h₁
  · refine Or.inr (Or.inl ?_)
    linarith only [h₁,hout i,hout j,hl j,hp (last i)]
  · refine Or.inr (Or.inr ?_)
    unfold BranchInside at h₁
    have h₂ := radius_nonneg (center x (first j) - center x (first i))
    linarith only [h₁,h₂,hout j,hin i,hl i,hl j,hp (last i)]
  · refine Or.inl ?_
    unfold BranchInside at h₁
    constructor
    · linarith only [h₁,hout i,hin j,hp (last i)]
    · linarith only [h₁,hr,hout i,hin j,hp (last i)]

/-- Near such a drawing the relation does not change. -/
theorem below_stable (hA : 2 ≤ A) (hB : A^2 < B) (hx : x₀ ∈ validClosure A B s) (i j : Branch s) :
    ∀ᶠ x in 𝓝 x₀, Below B x i j ↔ Below B x₀ i j := by
  have hB₁ : 1 ≤ B := by nlinarith only [hA,hB]
  have hp (k : Diagram.Node s) : 0 < size B x₀ k :=
    Diagram.positive (zero_lt_one.trans_le hB₁) x₀ k
  by_cases hij : i = j
  · subst hij
    have hn (x : Data s) : ¬ Below B x i i := fun h => h.2.not_ge (size_first_le hB₁ x i)
    exact .of_forall fun x => iff_of_false (hn x) (hn x₀)
  have hd := continuous_distance (s := s) (first i) (first j)
  rcases below_cases hA hB hx hij with ⟨h₁,h₂⟩ | h₁ | h₁
  · have hr := radius_nonneg (center x₀ (first i) - center x₀ (first j))
    have h₃ : radius (center x₀ (first i) - center x₀ (first j)) < size B x₀ (first j) := by
      linarith only [h₁,hr,hp (first j)]
    have h₄ : size B x₀ (last i) < size B x₀ (first j) := by linarith only [h₂,hp (last i)]
    filter_upwards [(isOpen_lt hd (continuous_size B _)).mem_nhds h₃,
      (isOpen_lt (continuous_size B (last i)) (continuous_size B _)).mem_nhds h₄] with x h h'
    exact iff_of_true ⟨h,h'⟩ ⟨h₃,h₄⟩
  · have h₃ : size B x₀ (first j) < radius (center x₀ (first i) - center x₀ (first j)) := by
      linarith only [h₁,hp (first j)]
    filter_upwards [(isOpen_lt (continuous_size B _) hd).mem_nhds h₃] with x h
    exact iff_of_false (fun h' => h'.1.not_gt h) fun h' => h'.1.not_gt h₃
  · have h₃ : size B x₀ (first j) < size B x₀ (last i) := by linarith only [h₁,hp (first j)]
    filter_upwards [(isOpen_lt (continuous_size B _) (continuous_size B (last i))).mem_nhds h₃]
      with x h
    exact iff_of_false (fun h' => h'.2.not_gt h) fun h' => h'.2.not_gt h₃

theorem kids_stable (hA : 2 ≤ A) (hB : A^2 < B) (hx : x₀ ∈ validClosure A B s) :
    ∀ᶠ x in 𝓝 x₀, ∀ p, kids B x p = kids B x₀ p := by
  classical
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    below_stable hA hB hx i j] with x h p
  ext j
  rw [kids,kids,Finset.mem_filter,Finset.mem_filter]
  cases p <;> simp only [h]

/-- A closed inequality which holds for the branches of every valid
drawing also holds on the closure. -/
theorem kids_closed (hA : 2 ≤ A) (hB : A^2 < B) (hx : x₀ ∈ validClosure A B s)
    {f g : Data s → ℝ} (hf : Continuous f) (hg : Continuous g) {p : Option (Branch s)}
    {J : Finset (Branch s)} (hJ : J ⊆ kids B x₀ p)
    (h : ∀ x, Valid A B x → J ⊆ kids B x p → f x ≤ g x) : f x₀ ≤ g x₀ := by
  have hfr : ∃ᶠ x in 𝓝 x₀, f x - g x ≤ 0 := by
    refine ((mem_closure_iff_frequently.mp hx).and_eventually (kids_stable hA hB hx)).mono ?_
    intro x hx
    exact sub_nonpos.mpr (h x hx.1 (by rw [hx.2 p]; exact hJ))
  exact sub_nonpos.mp (le_of_tendsto_of_frequently ((hf.sub hg).tendsto x₀) hfr)

theorem extent_pos (hB : 0 < B) (x : Data s) (i : Branch s) : 0 < extent B x i := by
  cases i with
  | inl i => exact Diagram.positive hB x (last (.inl i))
  | inr i => exact mul_pos (Diagram.positive hB x (last (.inr i))) unit_pos

theorem extent_le (hB : 0 < B) (x : Data s) (i : Branch s) :
    extent B x i ≤ size B x (last i) := by
  cases i with
  | inl i => exact le_rfl
  | inr i => exact mul_le_of_le_one_right (Diagram.positive hB x _).le (by unfold unit; norm_num)

/-- The balls of two children of one branch are separate. -/
theorem kids_apart (hA : 4096 ≤ A) (hB : A^2 < B) (hx : x₀ ∈ validClosure A B s)
    {p : Option (Branch s)} {i j : Branch s} (hi : i ∈ kids B x₀ p) (hj : j ∈ kids B x₀ p)
    (hij : i ≠ j) :
    Disjoint (Ball (center x₀ (first i)) (extent B x₀ i))
      (Ball (center x₀ (first j)) (extent B x₀ j)) := by
  classical
  have hA₂ : 2 ≤ A := by linarith only [hA]
  have hA₁ : 1 < A := by linarith only [hA]
  have hBpos : 0 < B := by nlinarith only [hA,hB]
  have h := kids_closed hA₂ hB hx (J := {i,j})
    (f := fun x => extent B x i + extent B x j)
    (g := fun x => radius (center x (first i) - center x (first j)))
    ((continuous_extent B i).add (continuous_extent B j)) (continuous_distance _ _)
    (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)) fun x hv hJ => by
      have hi' := hJ (Finset.mem_insert_self i {j})
      have hj' := hJ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      rw [kids_eq hA₁ hB hv] at hi' hj'
      have h₁ := Diagram.Forest.sibling_margin hv hA₁ hB hi' hj' hij (u := 1) (v := 1)
        hA₁.le hA₁.le
      linarith only [h₁,extent_le hBpos x i,extent_le hBpos x j]
  refine Set.disjoint_left.mpr fun y hy hz => ?_
  have h₁ : radius (y - center x₀ (first i)) < extent B x₀ i := hy
  have h₂ : radius (y - center x₀ (first j)) < extent B x₀ j := hz
  have h₃ := radius_sub_le (center x₀ (first i)) y (center x₀ (first j))
  rw [radius_comm _ y] at h₃
  linarith only [h,h₁,h₂,h₃]

/-- The ball of a child lies in the small ball of its chain. -/
theorem kids_inside (hA : 4096 ≤ A) (hB : A^2 < B) (hx : x₀ ∈ validClosure A B s)
    {i : Diagram.Chain s} {j : Branch s} (hj : j ∈ kids B x₀ (some (.inr i))) :
    Ball (center x₀ (first j)) (extent B x₀ j) ⊆ Ball (x₀.2 i).1 ((x₀.2 i).2.val * unit) := by
  have hA₂ : 2 ≤ A := by linarith only [hA]
  have hA₁ : 1 < A := by linarith only [hA]
  have hApos : 0 < A := by linarith only [hA]
  have hBpos : 0 < B := by nlinarith only [hA,hB]
  have hfirst (x : Data s) : size B x (first (.inr i)) = (x.2 i).2.val := by
    change (x.2 i).2.val * B^0 = _
    rw [pow_zero,mul_one]
  have h := kids_closed hA₂ hB hx (J := {j})
    (f := fun x => radius (center x (first j) - center x (first (.inr i))) + extent B x j)
    (g := fun x => size B x (first (.inr i)) * unit)
    ((continuous_distance _ _).add (continuous_extent B j)) ((continuous_size B _).mul_const _)
    (Finset.singleton_subset_iff.mpr hj) fun x hv hJ => by
      have hj' := hJ (Finset.mem_singleton_self j)
      rw [kids_eq hA₁ hB hv] at hj'
      have h₁ := Diagram.Forest.child_margin hA₁ hB hj'
      have h₂ := Diagram.positive hBpos x (first (.inr i))
      have h₃ := Diagram.positive hBpos x (last j)
      have h₄ : size B x (first (.inr i)) / A ≤ size B x (first (.inr i)) * unit := by
        unfold unit
        rw [div_le_iff₀ hApos]
        nlinarith only [mul_le_mul_of_nonneg_left hA h₂.le,h₂]
      have h₅ := mul_le_mul_of_nonneg_right hA₁.le h₃.le
      rw [radius_comm] at h₁
      linarith only [h₁,h₄,h₅,extent_le hBpos x j]
  intro y hy
  have h₁ : radius (y - center x₀ (first j)) < extent B x₀ j := hy
  have h₂ := radius_sub_le y (center x₀ (first j)) (x₀.2 i).1
  rw [hfirst] at h
  change radius (center x₀ (first j) - (x₀.2 i).1) + _ ≤ _ at h
  change radius (y - (x₀.2 i).1) < _
  linarith only [h,h₁,h₂]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
