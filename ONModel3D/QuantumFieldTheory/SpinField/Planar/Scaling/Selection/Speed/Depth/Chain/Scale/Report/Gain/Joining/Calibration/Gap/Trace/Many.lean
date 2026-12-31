module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tensor

/-! Test each active coordinate separately and ignore the others.
Substituting a batch at the root preserves precisely this property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Network Network.Flow Finset Function
open Slot (Mass Local point)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial

variable {κ : Type} {F : Frame κ} {u : ℝ} {n : ℕ}
    {R S : Finset (Fin n)} {k : Fin n}
local notation "E" => Mass F u

structure Many (R : Finset (Fin n)) (f : (Fin n → E) → ℝ) : Prop where
  active : ∀ V i, i ∈ R → Tested (fun x => f (update V i x))
  off : ∀ V i, i ∉ R → ∀ x, f (update V i x) = f V

namespace Many

variable {f g : (Fin n → Mass F u) → ℝ}

theorem agree (η : Wide) (hf : Many R f) (hg : Many R g)
    (h : ∀ x : Fin n → Local F u, f (fun i => point η (x i)) = g (fun i => point η (x i))) :
    f = g := by
  have aux (s : Finset (Fin n)) (V : Fin n → E)
      (hV : ∀ i ∉ s, ∃ w, V i = point η w) : f V = g V := by
    induction s using Finset.induction_on generalizing V with
    | empty =>
      choose x hx using fun i => hV i (notMem_empty _)
      rw [funext hx]
      exact h x
    | @insert i s hi ih =>
      have hp (w : Local F u) : f (update V i (point η w)) = g (update V i (point η w)) := by
        refine ih (update V i (point η w)) fun j hj => ?_
        by_cases he : j = i
        · subst j
          exact ⟨_,update_self ..⟩
        rw [update_of_ne he]
        exact hV j (by simpa only [mem_insert,he,false_or] using hj)
      by_cases he : i ∈ R
      · have hx := congrFun ((hf.active V i he).ext_point η (hg.active V i he) hp) (V i)
        simpa only [update_eq_self] using hx
      have hw := hp ⟨Letter.Period.Magnetic.Placement.empty,
        Letter.Period.Magnetic.Placement.valid_empty F u⟩
      rwa [hf.off V i he,hg.off V i he] at hw
  exact funext fun V => aux univ V (fun i hi => (hi (mem_univ _)).elim)

theorem substitute (hg : Many R g) (hk : k ∈ R) (hs : Disjoint S R)
    (q : (Fin n → E) → E)
    (hq : ∀ L : Table.Map (Local F u), Many (insert k S) (fun V => N.eval _ (q V) L)) :
    Many (S ∪ R) (fun V => g (update V k (q V))) := by
  have fixed (V : Fin n → E) (i : Fin n) (hi : i ∉ insert k S) (x : E) :
      q (update V i x) = q V := by
    exact N.ext fun L => (hq L).off V i hi x
  have commute (V : Fin n → E) (i : Fin n) (hi : i ∉ insert k S) (x : E) :
      update (update V i x) k (q (update V i x)) = update (update V k (q V)) i x := by
    rw [fixed V i hi]
    exact update_comm (fun h => hi (mem_insert.mpr (.inl h))) _ _ _
  constructor
  · intro V i hi
    by_cases he : i ∈ insert k S
    · obtain ⟨L,hL⟩ := hg.active V k hk
      obtain ⟨P,hP⟩ := (hq L).active V i he
      refine ⟨P,fun x => ?_⟩
      change g (update (update V i x) k _) = _
      rw [← hP]
      rcases mem_insert.mp he with e|e
      · subst i
        rw [update_idem]
        exact hL _
      have hne := disjoint_left.mp hs e
      have ht : i ≠ k := fun h => hne (h.symm ▸ hk)
      rw [update_comm ht,hg.off _ i hne]
      exact hL _
    have hr := (mem_union.mp hi).resolve_left (fun h => he (mem_insert_of_mem h))
    simpa only [commute V i he] using hg.active (update V k (q V)) i hr
  intro V i hi x
  have hr : i ∉ R := fun h => hi (mem_union_right _ h)
  have he : i ∉ insert k S := fun h => (mem_insert.mp h).elim
    (fun e => hr (e.symm ▸ hk)) (fun e => hi (mem_union_left _ e))
  rw [commute V i he,hg.off _ i hr]

end Many
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
