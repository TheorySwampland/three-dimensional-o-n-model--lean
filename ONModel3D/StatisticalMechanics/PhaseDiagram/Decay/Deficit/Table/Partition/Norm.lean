module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Sort
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Mean

/-! Norms of the tables which come from the exponential. Every partition gives a
tensor product, whose norm is the product of the norms of the blocks. slow/stratum.md,
the second line of (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series
open Tensor (square cumulant joint appell third)

variable {J V : Type} [DecidableEq J] [Fintype V]

/-- The sites of a part of a partition. -/
def part {B : Finset J} (π : Finpartition B) (A : π.parts) (x : {i // i ∈ B} → V) :
    {i // i ∈ A.1} → V := fun i => x ⟨i, π.subset A.2 i.2⟩

/-- A family of tables, one for every block. -/
abbrev Family (J V : Type) : Type := ∀ A : Finset J, ({i // i ∈ A} → V) → ℝ

/-- The square norm of the tensor product over a partition. -/
theorem size_part {B : Finset J} (π : Finpartition B) (K : Family J V) :
    size (fun x : {i // i ∈ B} → V => ∏ A : π.parts, K A.1 (part π A x)) =
      ∏ A ∈ π.parts, size (K A) := by
  rw [← prod_coe_sort π.parts fun A => size (K A)]
  exact size_tensor π.equivSigmaParts.symm fun A : π.parts => K A.1

/-- The norm of the tensor product over a partition, the rows are the slots with the
property `s`. -/
theorem IsCross.part {B : ∀ {α β : Type} [Fintype α] [Fintype β], (α → β → ℝ) → ℝ → Prop}
    (hB : IsCross B) {D : Finset J} (π : Finpartition D) {K : Family J V} {c : Finset J → ℝ}
    (s : J → Prop) [DecidablePred s]
    (h : ∀ A ∈ π.parts, B (bend (fun i : {i // i ∈ A} => s i) (K A)) (c A)) :
    B (bend (fun i : {i // i ∈ D} => s i) fun x : {i // i ∈ D} → V =>
      ∏ A : π.parts, K A.1 (part π A x)) (∏ A ∈ π.parts, c A) := by
  rw [← prod_coe_sort π.parts c]
  exact hB.tensor (A := π.parts) (I := fun A => {i // i ∈ A.1}) π.equivSigmaParts.symm
    (fun i => s i) fun A => h A.1 A.2

/-- The coefficients of a family of tables at given sites. -/
def Family.at {B : Finset J} (K : Family J V) (x : {i // i ∈ B} → V) : Series J ℝ :=
  fun A => if h : A ⊆ B then K A fun i => x ⟨i, h i.2⟩ else 0

omit [Fintype V] in
theorem Family.expo_at {B : Finset J} (K : Family J V) (x : {i // i ∈ B} → V) :
    expo (K.at x) B = ∑ π : Finpartition B, ∏ A : π.parts, K A.1 (part π A x) := by
  refine sum_congr rfl fun π _ => ?_
  refine (prod_coe_sort π.parts fun A => K.at x A).symm.trans ?_
  exact prod_congr rfl fun A _ => dite_eq_left (π.subset A.2)

/-- The square norm of the exponential. -/
theorem Family.size_expo (B : Finset J) (K : Family J V) :
    size (fun x : {i // i ∈ B} → V => expo (K.at x) B) ≤
      expo (fun A => size (K A) : Series J ℝ) B := by
  simp only [K.expo_at]
  refine (size_sum _ _).trans (le_of_eq ?_)
  exact sum_congr rfl fun π _ => size_part π K

/-- The norm of the exponential as a matrix. -/
theorem IsCross.exponential {B : ∀ {α β : Type} [Fintype α] [Fintype β], (α → β → ℝ) → ℝ → Prop}
    (hB : IsCross B) (D : Finset J) {K : Family J V} {c : Series J ℝ}
    (s : J → Prop) [DecidablePred s]
    (h : ∀ A ⊆ D, A.Nonempty → B (bend (fun i : {i // i ∈ A} => s i) (K A)) (c A)) :
    B (bend (fun i : {i // i ∈ D} => s i) fun x : {i // i ∈ D} → V => expo (K.at x) D)
      (expo c D) := by
  simp only [K.expo_at]
  exact hB.sum univ fun π _ => hB.part π s fun A hA =>
    h A (π.subset hA) (π.nonempty_of_mem_parts hA)

/-- The slots of two complementary sets. -/
def halves (S : Finset J) [Fintype J] : (Σ b : Bool, {i // i ∈ if b then S else Sᶜ}) ≃ J where
  toFun p := p.2.1
  invFun j := if h : j ∈ S then ⟨true, j, h⟩ else ⟨false, j, by simpa using h⟩
  left_inv := by
    rintro ⟨b, j, hj⟩
    cases b
    · have : j ∉ S := by simpa using hj
      simp [this]
    · have : j ∈ S := by simpa using hj
      simp [this]
  right_inv j := by
    by_cases h : j ∈ S
    · exact congrArg (fun p : Σ b : Bool, {i // i ∈ if b then S else Sᶜ} => p.2.1) (dite_eq_left h)
    · exact congrArg (fun p : Σ b : Bool, {i // i ∈ if b then S else Sᶜ} => p.2.1) (dite_eq_right h)

variable [Fintype J]

theorem size_halves (S : Finset J) (F : ({i // i ∈ S} → V) → ℝ) (G : ({i // i ∈ Sᶜ} → V) → ℝ) :
    size (fun x : J → V => F (fun i => x i) * G fun i => x i) = size F * size G := by
  have := size_tensor (V := V) (halves S) fun b => Bool.rec G F b
  simp only [Fintype.prod_bool] at this
  exact this

theorem IsCross.halves {B : ∀ {α β : Type} [Fintype α] [Fintype β], (α → β → ℝ) → ℝ → Prop}
    (hB : IsCross B) (S : Finset J) {F : ({i // i ∈ S} → V) → ℝ} {G : ({i // i ∈ Sᶜ} → V) → ℝ}
    (s : J → Prop) [DecidablePred s] {c d : ℝ}
    (hF : B (bend (fun i : {i // i ∈ S} => s i) F) c)
    (hG : B (bend (fun i : {i // i ∈ Sᶜ} => s i) G) d) :
    B (bend s fun x : J → V => F (fun i => x i) * G fun i => x i) (c * d) := by
  have := hB.tensor (V := V) (Partition.halves S) s (K := fun b => Bool.rec G F b)
    (c := fun b => Bool.rec d c b) fun b => by cases b; exacts [hG, hF]
  simp only [Fintype.prod_bool] at this
  exact this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
