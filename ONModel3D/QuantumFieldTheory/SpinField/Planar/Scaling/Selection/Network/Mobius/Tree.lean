module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Lattice.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The table of a marked diagram. It is built from the inside by recursion
on the branches. Its nesting relation keeps a distance from its boundary
on valid drawings, where it is the inclusion of the protected regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT MvPolynomial
open Critical.Interaction (Kernel)
open Diagram (Shape Data Branch Leg Chain first last center size Valid outer innerRadius
  BranchInside cover_radii)

namespace Table

variable {K : Kernel 2} {Δ A : ℝ} {κ : Type} [Fintype κ] {s : Shape} {x : Data s}

/-- The finite tables of one elimination. -/
structure Kit (κ : Type) where
  entry : κ → κ → ℝ
  inner : κ → Table
  outer : κ → Table

/-- The elimination at a mark with center `c` and radius `R`. -/
def mark (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (c : Point 2) (R : ℝ) (X : Table) : Table :=
  zoom Δ c R (cut K Δ k.entry k.inner k.outer (zoom Δ (-(R⁻¹ • c)) R⁻¹ X))

/-- The first marks of a chain, from the inside. -/
def run (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (B : ℝ) (c : Point 2) (R : ℝ) : ℕ → Table → Table
  | 0, X => X
  | n+1, X => mark K Δ k c (R * B^n) (run K Δ k B c R n X)

/-- One branch lies in the hole of another one. The condition is far from
its boundary for every valid drawing. -/
def Below (B : ℝ) (x : Data s) (i j : Branch s) : Prop :=
  radius (center x (first i) - center x (first j)) < size B x (first j) ∧
    size B x (last i) < size B x (first j)

/-- The branches directly below a given one, or the roots. -/
def kids (B : ℝ) (x : Data s) (p : Option (Branch s)) : Finset (Branch s) := by
  classical
  exact Finset.univ.filter fun j => match p with
    | none => ∀ i, ¬ Below B x j i
    | some i => Below B x j i ∧ ∀ k, Below B x j k → ¬ Below B x k i

/-- The table of a branch. The first argument bounds the depth. -/
def tree (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (B : ℝ) (x : Data s) : ℕ → Branch s → Table
  | 0, _ => 1
  | _+1, .inl i => (x.1 i).2.1.val^Δ • X ((x.1 i).2.2,(x.1 i).1)
  | n+1, .inr i => run K Δ k B (x.2 i).1 (x.2 i).2.val (s.2.2 i + 1)
      (∏ j ∈ kids B x (some (.inr i)), tree K Δ k B x n j)

/-- The reading of a marked diagram. -/
def diagram (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (B : ℝ) (x : Data s) : ℝ :=
  value K (∏ j ∈ kids B x none, tree K Δ k B x (Fintype.card (Branch s)) j)

theorem size_first_le {B : ℝ} (hB : 1 ≤ B) (x : Data s) (i : Branch s) :
    size B x (first i) ≤ size B x (last i) := by
  rw [Diagram.Lattice.size_last]
  have := (Diagram.positive (zero_lt_one.trans_le hB) x (first i)).le
  exact le_mul_of_one_le_left this (one_le_pow₀ hB)

/-- On valid drawings the condition is the inclusion of the protected
regions. -/
theorem below_iff {B : ℝ} (hA : 1 < A) (hB : A^2 < B) (h : Valid A B x) (i j : Branch s) :
    Below B x i j ↔ BranchInside A B x i j := by
  have hB₁ : 1 ≤ B := by nlinarith only [hA,hB]
  have hBpos : 0 < B := zero_lt_one.trans_le hB₁
  have hApos : 0 < A := zero_lt_one.trans hA
  have hs (i : Branch s) : 0 < size B x (first i) := Diagram.positive hBpos x (first i)
  have hl (i : Branch s) : 0 < size B x (last i) := Diagram.positive hBpos x (last i)
  have hu (i : Branch s) : size B x (last i) < outer A B x i :=
    (lt_mul_iff_one_lt_left (hl i)).mpr hA
  have hin (i : Branch s) : innerRadius A B x i ≤ size B x (first i) / A := by
    cases i with
    | inl i => exact div_nonneg (hs (.inl i)).le hApos.le
    | inr i => exact le_rfl
  have hdiv (i : Branch s) : size B x (first i) / A < size B x (first i) := div_lt_self (hs i) hA
  have hrad (u : Point 2) : 0 ≤ radius u := radius_nonneg u
  constructor
  · rintro ⟨h₁,h₂⟩
    by_cases hij : i = j
    · subst hij
      exact (h₂.not_ge (size_first_le hB₁ x i)).elim
    rcases h.separated_cover hA hB hij with hext | hji | hij'
    · have h₃ := hu j
      have h₄ := size_first_le hB₁ x j
      have h₅ := (hl i).trans (hu i)
      linarith only [hext,h₁,h₃,h₄,h₅]
    · unfold BranchInside at hji
      have h₃ := hu j
      have h₄ := size_first_le hB₁ x j
      have h₅ := hin i
      have h₆ := hdiv i
      have h₇ := size_first_le hB₁ x i
      have h₈ := hrad (center x (first j) - center x (first i))
      linarith only [hji,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
    · exact hij'
  · intro hij
    unfold BranchInside at hij
    have h₃ := hin j
    have h₄ := hdiv j
    have h₅ := hu i
    have h₆ := hl i
    have h₇ := hrad (center x (first i) - center x (first j))
    constructor <;> linarith only [hij,h₃,h₄,h₅,h₆,h₇]

theorem kids_eq {B : ℝ} (hA : 1 < A) (hB : A^2 < B) (h : Valid A B x) (p : Option (Branch s)) :
    kids B x p = Diagram.Forest.children A B x Finset.univ p := by
  classical
  ext j
  rw [kids,Finset.mem_filter,Diagram.Forest.mem_children]
  cases p with
  | none =>
    simp only [Diagram.Forest.IsParent,below_iff hA hB h,Finset.mem_univ,true_and,
      forall_const]
  | some i =>
    simp only [Diagram.Forest.IsParent,below_iff hA hB h,Finset.mem_univ,true_and,
      forall_const]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
