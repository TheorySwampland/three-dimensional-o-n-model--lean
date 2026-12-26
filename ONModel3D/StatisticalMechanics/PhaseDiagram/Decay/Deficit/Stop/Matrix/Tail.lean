module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Selected
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Tail

/-! Recovering all live endpoints of the selected rows by testing on vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

open Walk (Entry)
open scoped Classical

variable {I I' : Mark R} {β : ℝ} {Y : Type} [Fintype Y] [DecidableEq Y]

def restrict (P : Board μ s w R K J) (I : Mark R) (D : Set (Entry ↥(slab s w R))) (t : ℕ)
    (a : Cell J K ↥(slab s w R)) : ℝ :=
  if a ∈ Deficit.One.rear K J D t then P.coeff I a else 0

theorem project_restrict (P : Board μ s w R K J) (I : Mark R) (D : Set (Entry ↥(slab s w R)))
    (t : ℕ) : Project (P.restrict I D t) (P.coeff I) := by
  intro a
  unfold restrict
  split_ifs
  exacts [Or.inr rfl,Or.inl rfl]

/-- An interval of reports and a group of tables, irrespective of the endpoint. -/
def select (D : Set (Entry ↥(slab s w R))) (l u : ℕ)
    (p : Fin K × Cell J K ↥(slab s w R)) : Prop :=
  l ≤ p.1.val ∧ p.1.val ≤ u ∧ Report.table p.2 ∈ D

def read (P : Board μ s w R K J) (I' : Mark R) (k : Fin K)
    (F : Entry ↥(slab s w R) → Entry ↥(slab s w R) → ℝ)
    (z : Cell J K ↥(slab s w R) → ℝ) (x : Entry ↥(slab s w R)) : ℝ :=
  ∑ b, if k.val < Report.final b then P.coeff I' b * F x (Report.table b) * z b else 0

theorem value (P : Board μ s w R K J) (I' : Mark R) (k : Fin K)
    (F : Entry ↥(slab s w R) → Entry ↥(slab s w R) → ℝ)
    (z : Cell J K ↥(slab s w R) → ℝ) (a : Cell J K ↥(slab s w R))
    (c : Cell J K ↥(slab s w R) → ℝ) :
    (raise Report.final c (P.coeff I') Report.table k F *ᵥ z) a =
      if k.val < Report.final a then c a * P.read I' k F z (Report.table a) else 0 := by
  simp only [mulVec,dotProduct,raise,of_apply,read]
  by_cases h : k.val < Report.final a
  · rw [ite_eq_left h,mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [h,true_and]
    split_ifs <;> ring
  · simp [h]

theorem masked (P : Board μ s w R K J) (act : ℕ → Record K → Prop) (I' : Mark R) (k : Fin K) (ξ : Record K)
    (z : Cell J K ↥(slab s w R) → ℝ) (a : Cell J K ↥(slab s w R))
    (c : Cell J K ↥(slab s w R) → ℝ) (Q : Fin K × Cell J K ↥(slab s w R) → Prop) :
    ((Schatten.rows Q (Schatten.stack K (fun j => raise Report.final c (P.coeff I')
      Report.table j (held (live act) P.H j ξ))) *ᵥ z) (k,a)) ^ 2 =
      if Q (k,a) ∧ k.val < Report.final a then
        (c a * P.read I' k (held (live act) P.H k ξ) z (Report.table a)) ^ 2 else 0 := by
  by_cases h : Q (k,a)
  · have hv := value (P := P) I' k (held (live act) P.H k ξ) z a c
    simp only [Schatten.rows,Schatten.stack,mulVec,dotProduct,of_apply,h,ite_true,true_and]
    rw [show (∑ b, raise Report.final c (P.coeff I') Report.table k (held (live act) P.H k ξ) a b *
      z b) = _ from hv]
    split_ifs <;> simp
  · simp [Schatten.rows,mulVec,dotProduct,h]

namespace Segment

variable (U : Segment P act I β Y) (D : Set (Entry ↥(slab s w R)))

/-- The terminal row coefficient is projected onto endpoints past the segment.
All the original endpoints are recovered with the same universal factor. -/
structure Covers (U : Segment P act I β Y) (D : Set (Entry ↥(slab s w R))) : Prop where
  weight : U.row = P.restrict I D (U.stop+1)
  stay : ∀ k : Fin K, U.start ≤ k.val → k.val ≤ U.stop → ∀ x ∈ D,
    Endpoint.alive P.site P.m x.2 (k.val+1) ≤ 4 * Endpoint.alive P.site P.m x.2 (U.stop+1)

end Segment
end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
