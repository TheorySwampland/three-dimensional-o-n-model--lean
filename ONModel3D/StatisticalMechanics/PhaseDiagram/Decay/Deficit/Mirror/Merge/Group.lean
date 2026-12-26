module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Room

/-! The relative free-label test of the first merge. Each label compares projections only
against the intersection of its strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Cumulant (Frame)
open Cumulant.Model (Param)

variable [Fintype ι] {P : Param} {l : ℕ} {L : ι → List (Finset ι)}

/-- The fixed strips may come from the normal coordinate and both tangential coordinates. -/
structure Groups (P : Param) (x : ι → Site) (L : ι → List (Finset ι)) : Prop where
  count : ∀ i, (L i).length ≤ 3
  center : ∀ i, ∀ U ∈ L i, i ∈ U
  gap : ∀ l, 1 ≤ l → l ≤ P.J → ∀ i, ∀ U ∈ L i, Strip x univ U 0 (room P l)

/-- The labels in every strip of `i`. -/
def shares (L : ι → List (Finset ι)) (i j : ι) : Prop := ∀ U ∈ L i, j ∈ U

/-- Relative freedom of a label in one block. There is no extra insertion. -/
def free (P : Param) (x : ι → Site) (L : ι → List (Finset ι)) (l : ℕ)
    (C : Finset (Option ι)) (i : ι) : Prop :=
  none ∉ C ∧ ∃ n : Normal, IsFace n ∧ ∀ j, j ≠ i → some j ∈ C → shares L i j →
    P.gap l ≤ |((n.ht (x i) - n.ht (x j) : ℤ) : ℝ)|

/-- Only the free-label test changes. Close pairs retain their usual meaning. -/
def frame (P : Param) (x : ι → Site) (L : ι → List (Finset ι)) : Frame ι :=
  ⟨x,fun _ _ => True,fun j => P.M^j,free P x L⟩

/-- Restrict an ambient strip to an actual block in the current state. -/
def restrict (C : Finset (Option ι)) (U : Finset ι) : Finset (Option ι) :=
  C ∩ U.map .some

omit [Fintype ι] in
theorem mem_restrict {C : Finset (Option ι)} :
    some i ∈ restrict C U ↔ some i ∈ C ∧ i ∈ U := by simp [restrict]

theorem Strip.restrict {C : Finset (Option ι)} {r g : ℕ} (hC : none ∉ C)
    (h : Strip x univ U 0 (room P l)) (hr : 4 * r + g ≤ room P l) :
    Strip (padded x) C (restrict C U) r g := by
  obtain ⟨_,n,hn,a,b,hab,hu,ht⟩ := h
  refine ⟨inter_subset_left,n,hn,a,b,hab,?_,?_⟩
  · intro j hj
    cases j with
    | none => exact absurd (mem_inter.1 hj).1 hC
    | some j => exact hu j (mem_restrict.1 hj).2
  · intro j hj
    obtain ⟨hj,hu⟩ := mem_sdiff.1 hj
    cases j with
    | none => exact absurd hj hC
    | some j =>
      have he := ht j (mem_sdiff.2 ⟨mem_univ _, fun hm => hu (mem_restrict.2 ⟨hj,hm⟩)⟩)
      change n.ht (x j) + 4 * r + g ≤ a ∨ b + 4 * r + g ≤ n.ht (x j)
      omega

omit [Fintype ι] in
theorem free_clear {C A : Finset (Option ι)} (hf : free P x L l C i) (ha : A ⊆ C) :
    ∃ n : Normal, IsFace n ∧ Clear A (padded x) (some i) n ⌈P.gap l⌉₊ ((L i).map (restrict A)) := by
  obtain ⟨hnone,n,hn,h⟩ := hf
  refine ⟨n,hn,fun j hj hji hL => ?_⟩
  cases j with
  | none => exact absurd (ha hj) hnone
  | some j =>
    have h₁ := h j (fun he => hji (congrArg some he)) (ha hj) fun U hu =>
      (mem_restrict.1 (hL _ (List.mem_map.2 ⟨U,hu,rfl⟩))).2
    rw [← Int.cast_abs] at h₁
    let t := |n.ht (x i) - n.ht (x j)|
    have h₂ : P.gap l ≤ (t.toNat : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg _)]
      exact h₁
    have h₃ := Int.ofNat_le.2 (Nat.ceil_le.2 h₂)
    rw [Int.toNat_of_nonneg (abs_nonneg _)] at h₃
    exact h₃

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
