module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Table

/-! The noise coefficient of the pair tables is a symmetric function of the two tables which is
known at its time, positive/companion.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset MeasureTheory Table.Partition
open Series (cut)

section Pull

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] (φ : I ↪ J)
  (p : Finset J → Prop) [DecidablePred p] (p' : Finset I → Prop) [DecidablePred p']

omit [Fintype J] [Fintype I] in
theorem pull_const (c : ℝ) : pull φ (const c : Series J ℝ) = const c := by
  ext B
  simp only [pull,const_apply,map_eq_empty]

omit [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] in
theorem pull_cut (h : ∀ B, p (B.map φ) ↔ p' B) (F : Series J ℝ) :
    pull φ (cut p F) = cut p' (pull φ F) := by
  ext B
  simp only [pull,cut,h]

omit [Fintype J] [Fintype I] in
theorem pull_expo_loga (h : ∀ B, p (B.map φ) ↔ p' B) (M : Series J ℝ) :
    pull φ (expo (-cut p (loga M))) = expo (-cut p' (loga (pull φ M))) := by
  rw [pull_expo,pull_neg,pull_cut φ p p' h]
  ext B
  refine expo_congr fun A _ hA => ?_
  rw [Series.neg_apply,Series.neg_apply,cut,cut,pull_loga φ M hA]

omit [Fintype J] [Fintype I] in
theorem pull_corrected (h : ∀ B, p (B.map φ) ↔ p' B) (M N : Series J ℝ) :
    pull φ (corrected p M N) = corrected p' (pull φ M) (pull φ N) := by
  rw [corrected,pull_mul,pull_expo_loga φ p p' h,corrected]

omit [Fintype J] [Fintype I] in
theorem pull_slope (ρ : ℝ) (M Mr : Series J ℝ) :
    pull φ (slope ρ M Mr) = slope ρ (pull φ M) (pull φ Mr) := by
  rw [slope,pull_mul,pull_sub,pull_mul,pull_const,pull_expo,pull_neg,slope]
  congr 1
  ext B
  refine expo_congr fun A _ hA => ?_
  rw [Series.neg_apply,Series.neg_apply,pull_loga φ M hA]

omit [Fintype J] [Fintype I] in
theorem pull_noiseTerm (h : ∀ B, p (B.map φ) ↔ p' B) (ρ : ℝ) (M Mr N Nr : Series J ℝ) :
    pull φ (noiseTerm p ρ M Mr N Nr) = noiseTerm p' ρ (pull φ M) (pull φ Mr) (pull φ N) (pull φ Nr) := by
  simp only [noiseTerm,pull_sub,pull_mul,pull_const,pull_corrected φ p p' h,pull_cut φ p p' h,
    pull_slope]

end Pull

namespace Walk

open Report

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)

/-- The slots of two tables. -/
def slots (Q : V → Ω → ℝ) (a b : Entry V) : Fin a.1 ⊕ Fin b.1 → Ω → ℝ :=
  Sum.elim (fun i => Q (a.2 i)) fun i => Q (b.2 i)

/-- The noise coefficient of the pair table, in units of the centered report. -/
def heat (Q : V → Ω → ℝ) (k : Fin K) (ξ : Record K) (a b : Entry V) : ℝ :=
  noiseTerm Table.Partition.Pure (T.drift k ξ) (moments (T.mean k.val ξ) (fun _ => 1) (slots Q a b))
    (moments (T.mean k.val ξ) (T.signal k ξ) (slots Q a b))
    (moments (T.wide k.val ξ) (fun _ => 1) (slots Q a b))
    (moments (T.wide k.val ξ) (T.raw k ξ) (slots Q a b)) univ / (1 - T.drift k ξ ^ 2)

theorem pure_swap {I I' : Type} [DecidableEq I] [DecidableEq I'] (B : Finset (I' ⊕ I)) :
    Table.Partition.Pure (B.map (Equiv.sumComm I' I).toEmbedding) ↔ Table.Partition.Pure B := by
  have h (i : I' ⊕ I) : side (Equiv.sumComm I' I i) = !side i := by rcases i with i | i <;> rfl
  rw [Table.Partition.Pure,Table.Partition.Pure,card_map]
  refine and_congr_left fun _ => ⟨fun k i hi j hj => ?_,fun k i hi j hj => ?_⟩
  · have h₁ := k _ (mem_map_of_mem _ hi) _ (mem_map_of_mem _ hj)
    simp only [Equiv.coe_toEmbedding,h] at h₁
    exact Bool.not_inj h₁
  · obtain ⟨i',hi',rfl⟩ := mem_map.mp hi
    obtain ⟨j',hj',rfl⟩ := mem_map.mp hj
    simp only [Equiv.coe_toEmbedding,h]
    rw [k i' hi' j' hj']

theorem heat_symm (Q : V → Ω → ℝ) (k : Fin K) (ξ : Record K) (a b : Entry V) :
    T.heat Q k ξ a b = T.heat Q k ξ b a := by
  let φ : Fin b.1 ⊕ Fin a.1 ↪ Fin a.1 ⊕ Fin b.1 := (Equiv.sumComm _ _).toEmbedding
  have h₁ (E : (Ω → ℝ) → ℝ) (F : Ω → ℝ) :
      pull φ (moments E F (slots Q a b)) = moments E F (slots Q b a) := by
    ext B
    simp only [pull,moments,prod_map]
    congr 1
    funext ω
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rcases i with i | i <;> rfl
  have h₂ := congrFun (pull_noiseTerm φ Table.Partition.Pure Table.Partition.Pure (fun B => pure_swap B) (T.drift k ξ)
    (moments (T.mean k.val ξ) (fun _ => 1) (slots Q a b))
    (moments (T.mean k.val ξ) (T.signal k ξ) (slots Q a b))
    (moments (T.wide k.val ξ) (fun _ => 1) (slots Q a b))
    (moments (T.wide k.val ξ) (T.raw k ξ) (slots Q a b))) univ
  rw [h₁,h₁,h₁,h₁,pull,map_univ_equiv] at h₂
  rw [heat,heat,h₂]

theorem known_heat (Q : V → Ω → ℝ) (k : Fin K) : Known k.val (T.heat Q k) := fun ξ ξ' h => by
  have h₁ : T.signal k ξ = T.signal k ξ' := funext fun ω => T.signal_known k ω ξ ξ' h
  have h₂ : T.raw k ξ = T.raw k ξ' := funext fun ω => T.raw_known k ω ξ ξ' h
  funext a b
  simp only [heat,drift,T.known_mean k.val h,T.known_wide k.val h,h₁,h₂]

/-- The rest of the step of the pair table, the drift. -/
def rest (Q : V → Ω → ℝ) (ε : ℝ) (k : Fin K) (ξ : Record K) (a b : Entry V) : ℝ :=
  T.pairTable Q (k.val+1) ξ a b - T.pairTable Q k.val ξ a b - ε * T.heat Q k ξ a b +
    T.lossTable Q k ξ a b

theorem pair_step (Q : V → Ω → ℝ) (ε : ℝ) (k : Fin K) (ξ : Record K) (a b : Entry V) :
    T.pairTable Q (k.val+1) ξ a b - T.pairTable Q k.val ξ a b =
      ε * T.heat Q k ξ a b + T.rest Q ε k ξ a b - T.lossTable Q k ξ a b := by
  rw [rest]
  ring

end Walk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
