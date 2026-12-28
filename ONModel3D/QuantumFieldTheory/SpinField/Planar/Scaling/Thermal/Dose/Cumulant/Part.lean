module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Group

/-! Completing a crossing family by the nonempty residual groups.
The original choice is recovered by retaining the parts that cross
a group boundary, so this completion never adds a partition factorial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open Finset
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition (Within)

variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {g : I → L} {q q' : Choice I} {s A : Finset I} {l : L} {i : I}
  {K : ℕ} {Q : I → Prop}

def residual (g : I → L) (s : Finset I) (l : L) : Finset I :=
  sᶜ.filter (fun i => g i = l)

omit [Fintype L] in
theorem mem_residual : i ∈ residual g s l ↔ i ∉ s ∧ g i = l := by simp [residual]

def leftover (g : I → L) (s : Finset I) : Finset (Finset I) :=
  (univ.image (residual g s)).erase ∅

theorem mem_leftover : A ∈ leftover g s ↔ A ≠ ∅ ∧ ∃ l, residual g s l = A := by
  simp [leftover]

theorem within_leftover (h : A ∈ leftover g s) : Within g A := by
  obtain ⟨_,l,rfl⟩ := mem_leftover.mp h
  exact fun _ hi _ hj => (mem_residual.mp hi).2.trans (mem_residual.mp hj).2.symm

theorem disjoint_leftover (g : I → L) (q : Choice I) :
    Disjoint q.2.parts (leftover g q.1) := by
  refine disjoint_left.mpr fun A hA h => ?_
  obtain ⟨_,l,rfl⟩ := mem_leftover.mp h
  obtain ⟨i,hi⟩ := q.2.nonempty_of_mem_parts hA
  exact (mem_residual.mp hi).1 (q.2.subset hA hi)

def complete (g : I → L) (q : Choice I) : Finpartition (univ : Finset I) :=
  Finpartition.ofExistsUnique (q.2.parts ∪ leftover g q.1) (fun _ _ => subset_univ _) (by
    intro i _
    by_cases h : i ∈ q.1
    · refine ⟨q.2.part i, ⟨mem_union_left _ (q.2.part_mem.mpr h),q.2.mem_part h⟩,?_⟩
      rintro A ⟨hA,hi⟩
      rcases mem_union.mp hA with ha | ha
      · exact (q.2.part_eq_of_mem ha hi).symm
      · obtain ⟨_,l,rfl⟩ := mem_leftover.mp ha
        exact ((mem_residual.mp hi).1 h).elim
    · have hi : i ∈ residual g q.1 (g i) := mem_residual.mpr ⟨h,rfl⟩
      refine ⟨residual g q.1 (g i), ⟨mem_union_right _ (mem_leftover.mpr
        ⟨ne_empty_iff_nonempty.mpr ⟨i,hi⟩,g i,rfl⟩),hi⟩,?_⟩
      rintro A ⟨hA,hi⟩
      rcases mem_union.mp hA with ha | ha
      · exact (h (q.2.subset ha hi)).elim
      · obtain ⟨_,l,rfl⟩ := mem_leftover.mp ha
        rw [(mem_residual.mp hi).2]) (by
    intro h
    rcases mem_union.mp h with ha | ha
    · exact q.2.ne_empty ha rfl
    · exact (mem_leftover.mp ha).1 rfl)

theorem complete_parts (g : I → L) (q : Choice I) :
    (complete g q).parts = q.2.parts ∪ leftover g q.1 := rfl

theorem recover (h : Valid g Q K q) :
    (complete g q).parts.filter (fun A => ¬Within g A) = q.2.parts := by
  ext A
  rw [complete_parts,mem_filter,mem_union]
  exact ⟨fun ⟨ha,hx⟩ => ha.resolve_right fun h => hx (within_leftover h),
    fun ha => ⟨Or.inl ha,(h A ha).2.2⟩⟩

theorem complete_inj (h : Valid g Q K q) (h' : Valid g Q K q')
    (he : complete g q = complete g q') : q = q' := by
  have ep := (recover h).symm.trans ((congrArg (fun P : Finpartition (univ : Finset I) =>
    P.parts.filter fun A => ¬Within g A) he).trans (recover h'))
  have es : q.1 = q'.1 := by
    rw [← q.2.biUnion_parts, ← q'.2.biUnion_parts, ep]
  rcases q with ⟨s,p⟩
  rcases q' with ⟨s',p'⟩
  dsimp only at es ep
  subst s'
  exact Sigma.ext rfl (heq_of_eq (Finpartition.ext ep))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
