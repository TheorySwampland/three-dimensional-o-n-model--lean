module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Definition

/-! A finite update at a time. Sorting the active marks makes the
sum of the individual changes telescope, also when the active set
depends on the old root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

section Order

variable {K V : Type*} [DecidableEq K] [AddCommGroup V]

/-- A mark sees precisely the earlier active marks. -/
def earlier (S : Finset K) (rank : K → ℝ) (k : K) : Finset K :=
  S.filter fun j => rank j < rank k

def increment (read : Finset K → V) (S : Finset K) (rank : K → ℝ) (k : K) : V :=
  read (insert k (earlier S rank k)) - read (earlier S rank k)

theorem sum_increment (read : Finset K → V) (S : Finset K) (rank : K → ℝ)
    (hr : Set.InjOn rank (S : Set K)) :
    ∑ k ∈ S, increment read S rank k = read S - read ∅ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp
    obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image S rank hs
    have hk' : earlier S rank k = S.erase k := by
      ext i
      rw [earlier,Finset.mem_filter,Finset.mem_erase]
      constructor
      · exact fun h => ⟨fun he => h.2.ne (congrArg rank he),h.1⟩
      · exact fun h => ⟨h.2,lt_of_le_of_ne (hmax i h.2) (fun he => h.1 (hr h.2 hk he))⟩
    have he (i : K) (hi : i ∈ S.erase k) : earlier S rank i = earlier (S.erase k) rank i := by
      ext j
      simp only [earlier,Finset.mem_filter,Finset.mem_erase]
      exact ⟨fun h => ⟨⟨fun hj => (h.2.trans_le (hmax i (Finset.mem_erase.mp hi).2)).ne
        (congrArg rank hj),h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    have hs' : ∑ i ∈ S.erase k, increment read S rank i = read (S.erase k) - read ∅ := by
      refine Eq.trans ?_ (ih (S.erase k) (Finset.erase_ssubset hk)
        (hr.mono (Finset.coe_subset.mpr (Finset.erase_subset k S))))
      exact Finset.sum_congr rfl fun i hi => by rw [increment,increment,he i hi]
    rw [← Finset.add_sum_erase S _ hk, hs', increment, hk', Finset.insert_erase hk, sub_add_sub_cancel]

end Order

/-- One insertion stage specified by its readings on subplans. Reverse
deletion will be the negative of the same construction. -/
structure Update (Ω I K : Type*) where
  roots : Ω → Site → Finset I
  marks : Ω → Site → Finset K
  active : Ω → I → Finset K
  rank : Ω → K → ℝ
  read : Ω → I → Finset K → Observable

namespace Update

variable {Ω I K : Type*} [DecidableEq K] (U : Update Ω I K)

/-- Only the marks influencing a given old root enter that root's local table. -/
def stage : Stage Ω I K where
  roots := U.roots
  marks := U.marks
  change ω i k :=
    if k ∈ U.active ω i then increment (U.read ω i) (U.active ω i) (U.rank ω) k else 0

def initial (ω : Ω) : Observable :=
  ∑ i ∈ U.roots ω 0, U.read ω i ∅

def final (ω : Ω) : Observable :=
  ∑ i ∈ U.roots ω 0, U.read ω i (U.active ω i)

/-- Every active mark is counted once, with a distinct order statistic
at each affected root. -/
structure Ordered (r : ℕ) (ω : Ω) : Prop where
  cells : Set.PairwiseDisjoint (box r : Set Site) (U.marks ω)
  localize : ∀ i ∈ U.roots ω 0, U.active ω i ⊆ (box r).biUnion (U.marks ω)
  distinct : ∀ i ∈ U.roots ω 0, Set.InjOn (U.rank ω) (U.active ω i : Set K)

variable {U} {r : ℕ} {ω : Ω}

theorem Ordered.telescope (h : U.Ordered r ω) :
    U.final ω - U.initial ω = ∑ u ∈ box r, U.stage.outgoing ω u := by
  rw [initial, final, ← Finset.sum_sub_distrib]
  unfold Stage.outgoing
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← sum_increment (U.read ω i) (U.active ω i) (U.rank ω) (h.distinct i hi)]
  change _ = ∑ u ∈ box r, ∑ k ∈ U.marks ω u, U.stage.change ω i k
  rw [← Finset.sum_biUnion h.cells]
  refine Eq.trans ?_ (Finset.sum_subset (h.localize i hi)
    (f := U.stage.change ω i) fun k _ hk => ite_eq_right hk)
  exact Finset.sum_congr rfl fun k hk => (ite_eq_left hk).symm

end Update

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
