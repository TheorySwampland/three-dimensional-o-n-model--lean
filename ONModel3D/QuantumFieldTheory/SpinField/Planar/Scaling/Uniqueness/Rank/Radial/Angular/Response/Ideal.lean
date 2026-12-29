module

public import Mathlib.Topology.ContinuousMap.Ideals
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! The closure of a space of tests stable under coordinate multiplication
is the closed ideal determined by the points that all tests miss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

namespace Response

theorem supported_closure {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T S : Set C(X,ℝ)}
    (hT : (Algebra.adjoin ℝ T).SeparatesPoints)
    (hS : ∀ f ∈ T, ∀ g ∈ S, f*g ∈ S)
    (u : C(X,ℝ)) (hu : ∀ x, u x ≠ 0 → ∃ g ∈ S, g x ≠ 0) :
    u ∈ closure (Submodule.span ℝ S : Set C(X,ℝ)) := by
  let A := Submodule.span ℝ S
  have base (f : C(X,ℝ)) (hf : f ∈ T) (g : C(X,ℝ)) (hg : g ∈ A) : f*g ∈ A := by
    unfold A at hg
    induction hg using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span (hS f hf z hz)
    | zero => rw [mul_zero]; exact A.zero_mem
    | add v w _ _ hv hw => rw [mul_add]; exact A.add_mem hv hw
    | smul c z _ hz => rw [mul_smul_comm]; exact A.smul_mem c hz
  have poly (f : C(X,ℝ)) (hf : f ∈ Algebra.adjoin ℝ T) : ∀ g ∈ A, f*g ∈ A := by
    refine Algebra.adjoin_induction (p := fun f _ => ∀ g ∈ A, f*g ∈ A) base ?_ ?_ ?_ hf
    · intro c z hz
      rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
      exact A.smul_mem c hz
    · intro f g _ _ h k z hz
      rw [add_mul]
      exact A.add_mem (h z hz) (k z hz)
    · intro f g _ _ h k z hz
      rw [mul_assoc]
      exact h _ (k z hz)

  let L := A.topologicalClosure
  have hc : IsClosed (L : Set C(X,ℝ)) := Submodule.isClosed_topologicalClosure _
  have ext (f : C(X,ℝ)) (g : C(X,ℝ)) (hg : g ∈ A) : f*g ∈ L := by
    have hd := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
      (Algebra.adjoin ℝ T) hT f
    refine closure_minimal (t := {v | v*g ∈ L}) ?_
      (hc.preimage (continuous_id.mul continuous_const)) hd
    exact fun v hv => Submodule.le_topologicalClosure _ (poly v hv g hg)
  let J : Ideal C(X,ℝ) := {
    carrier := L
    add_mem' := L.add_mem
    zero_mem' := L.zero_mem
    smul_mem' := by
      intro f g hg
      exact closure_minimal (s := (A : Set C(X,ℝ))) (t := {v | f*v ∈ L})
        (fun v hv => ext f v hv) (hc.preimage (continuous_const.mul continuous_id)) hg }
  change u ∈ J
  rw [← ContinuousMap.idealOfSet_ofIdeal_isClosed (I := J) hc,ContinuousMap.mem_idealOfSet]
  intro x hx
  by_contra hne
  obtain ⟨g,hg,hgx⟩ := hu x hne
  exact hx (ContinuousMap.mem_setOfIdeal.mpr
    ⟨g,Submodule.le_topologicalClosure _ (Submodule.subset_span hg),hgx⟩)

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
