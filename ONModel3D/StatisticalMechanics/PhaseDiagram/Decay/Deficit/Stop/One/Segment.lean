module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Tail

/-! Segments for the fixed terminal rows. Different orders may have different partitions.
The exceptional steps are charged directly, after summing their full noise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open Finset Endpoint Ladder
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V ι : Type} [DecidableEq V] {J K m : ℕ} {site : Fin K → V} {Λ : Scale V}

/-- The terminal rows of a segment have a fixed selection of tables of one order.
Segments of a given order have disjoint interiors. -/
structure Panel (site : Fin K → V) (m J : ℕ) (Λ : Scale V) (ι : Type) where
  lo : ι → ℕ
  hi : ι → ℕ
  select : ι → Set (Entry V)
  order : ι → ℕ
  edge : Finset (Fin K)
  bounds : ∀ i, lo i ≤ hi i ∧ hi i ≤ K
  rank : ∀ i, ∀ a ∈ select i, a.1 = order i
  unique : ∀ i j k, order i = order j → lo i ≤ k → k < hi i → lo j ≤ k → k < hi j → i = j
  recover : ∀ i, ∀ k : Fin K, lo i ≤ k.val → k.val < hi i → ∀ a ∈ select i,
    alive site m a.2 (k.val+1) ≤ 4 * alive site m a.2 (hi i)
  cover : ∀ k ∉ edge, ∀ a : Cell J K V, k.val < a.2.2.val →
    coef site m Λ.A Λ.L Λ.T Λ.height Λ.v a ≠ 0 →
    ¬ (a.1.val+1 ≤ J ∧ Rising Λ.A Λ.L Λ.T site Λ.height k a.2.1) →
    ∃ i, (lo i ≤ k.val ∧ k.val < hi i) ∧ Report.table a ∈ select i

namespace Panel

variable (P : Panel site m J Λ ι)

def cells (i : ι) := rear K J (P.select i) (P.hi i)

def lower : ι ⊕ ↥P.edge → ℕ := Sum.elim P.lo fun k => k.val.val

def upper : ι ⊕ ↥P.edge → ℕ := Sum.elim P.hi fun k => k.val.val+1

def support : ι ⊕ ↥P.edge → Set (Cell J K V) :=
  Sum.elim (fun i => whole K J (P.select i)) fun _ => Set.univ

theorem covered (I : Option (Set V)) (k : Fin K) (a : Cell J K V) (ha : k.val < a.2.2.val)
    (hw : weight site m J Λ I a ≠ 0)
    (hr : ¬ (a.1.val+1 ≤ J ∧ Rising Λ.A Λ.L Λ.T site Λ.height k a.2.1)) :
    ∃ i, (P.lower i ≤ k.val ∧ k.val < P.upper i) ∧ a ∈ P.support i := by
  by_cases he : k ∈ P.edge
  · exact ⟨.inr ⟨k,he⟩,⟨le_rfl,Nat.lt_succ_self _⟩,Set.mem_univ _⟩
  · have h₀ : coef site m Λ.A Λ.L Λ.T Λ.height Λ.v a ≠ 0 := (ite_ne_right_iff.mp hw).2
    obtain ⟨i,hi,hx⟩ := P.cover k he a ha h₀ hr
    exact ⟨.inl i,hi,hx⟩

variable [Fintype V] [Fintype ι]

def project (i : ι) := Report.trim (P.cells i)

def pieces (d : Fin K → Record K → EuclideanSpace ℝ (Cell J K V)) (ξ : Record K) :=
  ∑ k : Fin K, ∑ i, if P.lo i ≤ k.val ∧ k.val < P.hi i then ‖P.project i (d k ξ)‖ ^ 2 else 0

omit [Fintype ι] in
theorem edge_sum (c : Cell J K V → ℝ) (f : Fin K → Record K → Entry V → ℝ)
    (ξ : Record K) (k : Fin K) :
    (∑ i : ↥P.edge, if P.lower (.inr i) ≤ k.val ∧ k.val < P.upper (.inr i) then
      ∑ a : Cell J K V, if a ∈ P.support (.inr i) then
        (if k.val < a.2.2.val then (c a * f k ξ (Report.table a)) ^ 2 else 0) else 0 else 0) =
      if k ∈ P.edge then ‖Report.shift Report.final c Report.table f k ξ‖ ^ 2 else 0 := by
  have h₁ (i : ↥P.edge) : P.lower (.inr i) ≤ k.val ∧ k.val < P.upper (.inr i) ↔ i.val = k := by
    change i.val.val ≤ k.val ∧ k.val < i.val.val+1 ↔ i.val = k
    rw [Fin.ext_iff]
    omega
  simp only [h₁,support,Sum.elim_inr,Set.mem_univ,ite_true]
  by_cases hk : k ∈ P.edge
  · rw [sum_eq_single_of_mem ⟨k,hk⟩ (mem_univ _),ite_eq_left rfl,ite_eq_left hk,Report.norm_shift]
    · rfl
    · intro i _ hi
      exact ite_eq_right fun h => hi (Subtype.ext h)
  · rw [ite_eq_right hk]
    exact sum_eq_zero fun i _ => ite_eq_right fun (h : i.val = k) => hk (h ▸ i.property)

theorem recover_all (I : Option (Set V)) (f : Fin K → Record K → Entry V → ℝ) (ξ : Record K) :
    let c := weight site m J Λ I
    let d := Report.shift Report.final c Report.table f
    (∑ k : Fin K, ∑ i, if P.lower i ≤ k.val ∧ k.val < P.upper i then
      ∑ a : Cell J K V, if a ∈ P.support i then
        (if k.val < a.2.2.val then (c a * f k ξ (Report.table a)) ^ 2 else 0) else 0 else 0) ≤
      4 * P.pieces d ξ + ∑ k ∈ P.edge, ‖d k ξ‖ ^ 2 := by
  intro c d
  rw [pieces,mul_sum,show (∑ k ∈ P.edge, ‖d k ξ‖ ^ 2) =
    ∑ k, if k ∈ P.edge then ‖d k ξ‖ ^ 2 else 0 by rw [← sum_filter]; simp,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [Fintype.sum_sum_type,P.edge_sum,mul_sum]
  refine add_le_add (sum_le_sum fun i _ => ?_) le_rfl
  by_cases hi : P.lo i ≤ k.val ∧ k.val < P.hi i
  · rw [ite_eq_left (show P.lower (.inl i) ≤ k.val ∧ k.val < P.upper (.inl i) from hi),ite_eq_left hi]
    exact trim_tail site m J Λ I (P.select i) f k ξ hi.2 (P.bounds i).2 (P.recover i k hi.1 hi.2)
  · rw [ite_eq_right (show ¬(P.lower (.inl i) ≤ k.val ∧ k.val < P.upper (.inl i)) from hi),
      ite_eq_right hi,mul_zero]

end Panel

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
