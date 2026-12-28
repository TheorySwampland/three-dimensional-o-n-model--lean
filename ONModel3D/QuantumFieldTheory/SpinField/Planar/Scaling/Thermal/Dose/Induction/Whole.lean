module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Cluster

/-! Exactly one crossing choice contains the entire thermal group.
Every other choice uses only lower-order cumulants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Cumulant Finset
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {q : Choice I} {g : I → I} {A : Finset I} {m K : ℕ}
  {B η : ℝ} {x : I → LatticeBond} {r : I → ℝ}

def whole (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : Choice I :=
  ⟨univ,Finpartition.indiscrete univ_nonempty.ne_empty⟩

theorem whole_parts (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (whole I).2.parts = {univ} := rfl

theorem whole_mem (hi : Fintype.card I = m+1) (hk : m+1 ≤ K)
    (hs : Separated m B η x r g) :
    whole I ∈ choices g (fun _ => True) K := by
  refine mem_choices.mpr fun A hA => ?_
  rw [whole_parts,mem_singleton] at hA
  subst A
  refine ⟨fun _ _ => trivial,by rw [card_univ,hi]; exact hk,?_⟩
  intro h
  let i : I := Classical.arbitrary I
  have hc : (univ : Finset I) ⊆ fiber g (g i) :=
    fun j hj => mem_fiber.mpr (h j hj i (mem_univ _))
  have hle := (card_le_card hc).trans (hs.1 _)
  rw [card_univ,hi] at hle
  omega

theorem lower_order (hi : Fintype.card I = m+1) (hne : q ≠ whole I) (ha : A ∈ q.2.parts) :
    A.card ≤ m := by
  by_contra! h
  have hu : univ ⊆ A := by
    have := eq_of_subset_of_card_le (subset_univ A) (by rw [card_univ,hi]; exact h)
    exact this.symm.subset
  have he : q.1 = univ := eq_univ_of_forall fun i => q.2.subset ha (hu (mem_univ i))
  rcases q with ⟨s,P⟩
  dsimp only at ha he
  subst s
  have heA : A = univ := eq_univ_of_forall fun i => hu (mem_univ i)
  subst A
  apply hne
  refine Sigma.ext rfl (heq_of_eq (Finpartition.ext ?_))
  change P.parts = {univ}
  ext T
  rw [mem_singleton]
  constructor
  · intro hT
    obtain ⟨i,hi⟩ := P.nonempty_of_mem_parts hT
    exact P.eq_of_mem_parts hT ha hi (mem_univ _)
  · rintro rfl
    exact ha

omit [Nonempty I] in
theorem number (g : I → I) (h : Fintype.card I ≤ K) :
    (choices g (fun _ => True) K).card ≤ 2^(2^K) := by
  let f := fun q : Choice I => (complete g q).parts
  have hi : Set.InjOn f (choices g (fun _ => True) K : Set (Choice I)) := by
    intro q hq q' hq' he
    exact complete_inj (mem_choices.mp hq) (mem_choices.mp hq') (Finpartition.ext he)
  rw [← card_image_of_injOn hi]
  refine (card_le_univ _).trans ?_
  rw [Fintype.card_finset,Fintype.card_finset]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
end
