module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Shift

/-! The actual old view can be reconstructed from a mixed report and the outer table. Conversely the mixed report needs only the nearby part of that view and independent coins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open scoped Classical

variable {A B : Type} {n N : ℕ} {S U : Finset Site} {i : Site}

abbrev Full (A B : Type) (N : ℕ) := Ladder.Table (A × B) (A × B) N

def offset (i : Site) (U : Finset Site) : Set Site := {j | i+j ∈ U}

def regenerate (hw : window n i ⊆ S) (hn : box n ⊆ box N) (U : Finset Site)
    (y : Pattern (A × B) S) (w : Word A N) : Word (A × B) n :=
  fun j => kept (offset i U) j.val
    (y ⟨i+j.val,hw ((mem_move _ _).mpr j.property)⟩) (w ⟨j.val,hn j.property⟩)

variable [Nonempty A]

def rebuild (h : Inside S i N) (U : Finset Site)
    (η : Word (A × B) n) (z : Full A B N) : Pattern (A × B) S :=
  shown U fun j => if hj : -i+j.val ∈ box n then η ⟨-i+j.val,hj⟩
    else (z ⟨-i+j.val,h _ j.property⟩).1

theorem exterior (h : Inside S i N) (U : Finset Site) (η : Word (A × B) n)
    (φ : Pattern (A × B) S → ℝ) :
    ReadsOn (fun j : ↥(box N) => ¬ j.val ∈ (domain n : Set Site))
      (fun z => φ (rebuild h U η z)) := by
  intro z z' he
  refine congrArg φ (congrArg (shown U) ?_)
  funext j
  by_cases hj : -i+j.val ∈ box n
  · rw [dite_eq_left hj,dite_eq_left hj]
  rw [dite_eq_right hj,dite_eq_right hj]
  exact congrArg Prod.fst (he _ fun hm => hj (Critical.Cut.box_subset (Nat.sub_le n 4) hm))

theorem rebuild_toss (h : Inside S i N) (U : Finset Site) (hn : box n ⊆ box N)
    (z : Word (A × B) N) (w : Word A N) :
    rebuild h U (Ladder.report hn (toss (offset i U) z w)) (toss (offset i U) z w) =
      shown U (crop h z) := by
  funext j
  by_cases hj : -i+j.val ∈ box n
  · by_cases he : j.val ∈ U <;>
      simp [rebuild,shown,hj,Ladder.report,toss,kept,offset,he,crop]
  simp [rebuild,shown,hj,toss,crop]

variable [Nonempty B]

theorem regenerate_toss (h : Inside S i N) (hw : window n i ⊆ S) (hn : box n ⊆ box N)
    (U : Finset Site) (z : Word (A × B) N) (w : Word A N) :
    regenerate hw hn U (nearby (window n i) (shown U (crop h z))) w =
      Ladder.report hn (toss (offset i U) z w) := by
  funext j
  have hj : i+j.val ∈ window n i := (mem_move _ _).mpr j.property
  have he : crop h z ⟨i+j.val,hw hj⟩ = z ⟨j.val,hn j.property⟩ :=
    congrArg z (Subtype.ext (neg_add_cancel_left i j.val))
  by_cases hu : i+j.val ∈ U <;>
    simp only [regenerate,Ladder.report,toss,nearby,ite_eq_left hj,shown,he,kept,offset,
      Set.mem_ofPred_eq,hu,ite_true,ite_false,Prod.mk.eta]

def test (b : A) (z : Full A B N) : ℝ :=
  if (z ⟨0,Critical.mem_box_norm.mpr (by simp)⟩).1.1 = b then 1 else 0

omit [Nonempty A] [Nonempty B] in
theorem test_inner (b : A) :
    ReadsOn (fun j : ↥(box N) => j.val ∈ (box 0 : Set Site)) (test (B := B) b) := by
  intro z z' he
  have h := he ⟨0,Critical.mem_box_norm.mpr (by simp)⟩ (Critical.mem_box_norm.mpr (by simp))
  rw [test,test,h]

theorem test_toss (h : Inside S i N) (hi : i ∈ S) (U : Finset Site) (b : A)
    (z : Word (A × B) N) (w : Word A N) :
    test b (toss (offset i U) z w) = if symbol i (crop h z) = b then 1 else 0 := by
  have he : crop h z ⟨i,hi⟩ = z ⟨0,Critical.mem_box_norm.mpr (by simp)⟩ :=
    congrArg z (Subtype.ext (neg_add_cancel i))
  rw [symbol,fill_apply _ hi,he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
