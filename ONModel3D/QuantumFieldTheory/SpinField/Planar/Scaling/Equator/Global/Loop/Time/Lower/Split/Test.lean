module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Dual

/-! Joint and independent vacuum coordinates of a finite variational test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Splitting

open UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H}

open UniqueCFT.Entropy.PulseWord.Algebra

variable {a b c d : H →L[ℂ] H}

open UniqueCFT.Entropy

variable {T : Carrier H →L[ℂ] Carrier H}

theorem test_exists {h : Apart A B} (ht : T ∈ family h) :
    ∃ u : PulseWord.Algebra.Trial A B, T = ∑ i, tag (u.left i) (u.right i) := by
  obtain ⟨ι,hι,p,q,hp,hq,rfl⟩ := ht
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨Fintype.card ι,p ∘ e,q ∘ e,fun i => hp _,fun i => hq _⟩,?_⟩
  exact (Equiv.sum_comp e fun i => tag (p i) (q i)).symm

def basePoint (Ω : H) := origin Ω (pair Ω Ω)

theorem test_joint (u : PulseWord.Algebra.Trial A B) (Ω : H) :
    leftOut ((∑ i, tag (u.left i) (u.right i)) (basePoint Ω)) = u.joint Ω := by
  rw [sum_apply,map_sum]
  rfl

theorem test_reference (h : Apart A B) (u : PulseWord.Algebra.Trial A B) (Ω : H) :
    rightOut ((star (∑ i, tag (u.left i) (u.right i))) (basePoint Ω)) =
      (u.reference Ω : Product H) := by
  have he : star (∑ i, tag (u.left i) (u.right i)) =
      ∑ i, star (tag (u.left i) (u.right i)) :=
    star_sum Finset.univ (fun i => tag (u.left i) (u.right i))
  rw [he,sum_apply,map_sum]
  change _ = (Completion.toComplL : (H ⊗[ℂ] H) →L[ℂ] Product H) (u.reference Ω)
  rw [PulseWord.Algebra.Trial.reference,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [tag_star h (u.mem_left i) (u.mem_right i)]
  exact rep_pair _ _ Ω Ω

theorem test_bound {h : Apart A B} (ht : T ∈ family h) (hΩ : ‖Ω‖ = 1)
    {t : ℝ} (hs : 0 < t) :
    2 * (inner ℂ Ω (leftOut (T (basePoint Ω)))).re -
      (t * ‖leftOut (T (basePoint Ω))‖ ^ 2 + ‖rightOut ((star T) (basePoint Ω))‖ ^ 2) ≤
        resolvent Ω A B t := by
  obtain ⟨u,rfl⟩ := test_exists ht
  rw [test_joint,test_reference h,Completion.norm_coe]
  exact u.le_resolvent hΩ hs

theorem coupled_bound {h : Apart A B} (ht : T ∈ coupled h) (hΩ : ‖Ω‖ = 1)
    {t : ℝ} (hs : 0 < t) :
    2 * (inner ℂ Ω (leftOut (T (basePoint Ω)))).re -
      (t * ‖leftOut (T (basePoint Ω))‖ ^ 2 + ‖rightOut ((star T) (basePoint Ω))‖ ^ 2) ≤
        resolvent Ω A B t := by
  let Z := {q : Double.Space (Carrier H) |
    2 * (inner ℂ Ω (leftOut (Double.proj true q))).re -
    (t * ‖leftOut (Double.proj true q)‖ ^ 2 + ‖rightOut (Double.proj false q)‖ ^ 2) ≤
      resolvent Ω A B t}
  have hc : IsClosed Z := isClosed_le (by fun_prop) continuous_const
  have hsub : (Double.graphs (family h) (basePoint Ω) : Set _) ⊆ Z := by
    rintro _ ⟨S,hS,rfl⟩
    exact test_bound hS hΩ hs
  rw [← SetLike.mem_coe,coupled_set] at ht
  exact closure_minimal hsub hc (Double.graph_closed ht (basePoint Ω))

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
