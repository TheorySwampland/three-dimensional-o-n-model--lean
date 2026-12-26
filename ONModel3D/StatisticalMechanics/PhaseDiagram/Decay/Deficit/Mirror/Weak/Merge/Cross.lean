module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Merge.History

/-! A cut of the endpoint set which is narrow on one side and separated in a tangential projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

variable {L S : ℝ} {U : Finset ι}

/-- One nonempty cluster, and at least one endpoint of the same cumulant outside it. -/
structure Cross (x : ι → Site) (L S : ℝ) (U : Finset ι) : Prop where
  within : U.Nonempty
  outside : ∃ j, j ∉ U
  diam : ∀ i ∈ U, ∀ j ∈ U, Near S (x i) (x j)
  far : ∃ n : Normal, IsFace n ∧
    ∀ i ∈ U, ∀ j ∉ U, 6*L ≤ |((n.ht (x i)-n.ht (x j):ℤ):ℝ)|

omit [DecidableEq ι] in
theorem ht_near {x y : Site} {n : Normal} (hn : IsFace n) (h : Near S x y) :
    |((n.ht x - n.ht y:ℤ):ℝ)| ≤ 2*S := by
  rcases hn with ⟨c,rfl⟩|⟨c,d,hcd,t,ht,rfl⟩
  · change |((2*x c - 2*y c:ℤ):ℝ)| ≤ _
    rw [← mul_sub,Int.cast_mul,Int.cast_ofNat,abs_mul,abs_two]
    exact mul_le_mul_of_nonneg_left (h c) (by norm_num)
  change |((x c + t*x d - (y c + t*y d):ℤ):ℝ)| ≤ _
  rw [show x c + t*x d - (y c + t*y d) = (x c-y c) + t*(x d-y d) by ring,
    Int.cast_add,Int.cast_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,show |(t:ℝ)| = 1 by rcases ht with rfl|rfl <;> norm_num,one_mul,two_mul]
  exact add_le_add (h c) (h d)

omit [DecidableEq ι] in
theorem Cross.away (h : Cross x L S U) (hl : 0 < L) {i j : ι} (hi : i ∈ U) (hj : j ∉ U) :
    ¬ Near (2*L) (x i) (x j) := by
  obtain ⟨n,hn,hs⟩ := h.far
  intro he
  linarith [hs i hi j hj,ht_near hn he]

omit [DecidableEq ι] in
theorem Cross.same (h : Cross x L S U) (hl : 0 < L) {i j : ι} {r : ℝ} (hr : r ≤ L)
    (he : Near r (x i) (x j)) : i ∈ U ↔ j ∈ U := by
  constructor
  · intro hi
    by_contra hj
    exact h.away hl hi hj fun a => (he a).trans (by linarith)
  intro hj
  by_contra hi
  exact h.away hl hj hi fun a => by
    rw [← neg_sub,Int.cast_neg,abs_neg]
    exact (he a).trans (by linarith)

omit [DecidableEq ι] in
theorem Cross.wide (h : Cross x L S U) (hl : 0 < L) (hw : W ≤ L) :
    ¬ Count.Narrow W x := by
  obtain ⟨i,hi⟩ := h.within
  obtain ⟨j,hj⟩ := h.outside
  intro hn
  exact h.away hl hi hj fun c => by
    rw [Int.cast_sub]
    exact (hn i j c).trans (by linarith)

variable [Fintype ι]

def whole (ι : Type) [Fintype ι] : Finset (Finset (Option ι)) := {univ.map .some}

omit [DecidableEq ι] in
theorem whole_mem (i : ι) : some i ∈ (univ : Finset ι).map .some :=
  mem_map.mpr ⟨i,mem_univ i,rfl⟩

omit [DecidableEq ι] in
theorem whole_none : ∀ C ∈ whole ι, none ∉ C := by simp [whole]

omit [DecidableEq ι] in
theorem whole_family (h : 2 ≤ Fintype.card ι) : Family (whole ι) :=
  ⟨by simp [whole],fun C hC => by rwa [mem_singleton.mp hC,card_map,card_univ]⟩

omit [DecidableEq ι] in
theorem whole_cover (i : ι) : ∃ C ∈ whole ι, some i ∈ C :=
  ⟨_,mem_singleton_self _,whole_mem i⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
