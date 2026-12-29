module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Dual
public import UniqueCFT.Conformal.FiniteChain.SupportSpace
public import UniqueCFT.Entropy.WordTransport

/-! The joint and independent summands lie in their respective closed vacuum orbits. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open Set UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H}

private theorem map_dense_orbit {F : Type*} [TopologicalSpace F]
    {D : VonNeumannAlgebra H} (h : Cyclic D Ω) {f : H → F} (hf : Continuous f)
    {K : Set F} (hk : IsClosed K) (he : ∀ a ∈ D, f (a Ω) ∈ K) (x : H) :
    f x ∈ K := by
  refine closure_minimal ?_ (hk.preimage hf) (h x)
  rintro _ ⟨a,rfl⟩
  exact he a a.property

private theorem right_orbit {M : VonNeumannAlgebra (Carrier H)}
    (ha : Cyclic A Ω) (hb : Cyclic B Ω)
    (he : ∀ a ∈ A, ∀ b ∈ B,
      right (pair (a Ω) (b Ω)) ∈ Support.orbit M (right (pair Ω Ω))) (x : Product H) :
    right x ∈ Support.orbit M (right (pair Ω Ω)) := by
  let S := Support.orbit M (right (pair Ω Ω))
  refine total_pair (P := fun y => right y ∈ S) (S.isClosed.preimage right.continuous)
    (fun y z hy hz => ?_) (fun y z => ?_) x
  · rw [map_add]
    exact S.add_mem hy hz
  · apply map_dense_orbit ha (right.continuous.comp (first z).continuous) S.isClosed _ y
    intro a ha'
    exact map_dense_orbit hb (right.continuous.comp (second (a Ω)).continuous)
      S.isClosed (fun b hb' => he a ha' b hb') z

theorem joint_live (h : Apart A B) (ha : Cyclic A Ω) (x : H) :
    left x ∈ Support.orbit (coupled h) (left Ω) := by
  refine map_dense_orbit ha left.continuous (Support.orbit (coupled h) (left Ω)).isClosed ?_ x
  intro a hm
  have hz := Support.orbit_mem _ (left Ω) (mem_coupled h hm (one_mem B))
  rwa [tag,block_left,mul_one] at hz

theorem joint_copy (h : Apart A B) (ha : Cyclic A Ω) (hb : Cyclic B Ω) (x : Product H) :
    right x ∈ Support.orbit (coupled h) (right (pair Ω Ω)) := by
  refine right_orbit ha hb ?_ x
  intro a ha' b hb'
  have hz := Support.orbit_mem _ (right (pair Ω Ω)) (mem_coupled h ha' hb')
  rwa [tag,block_right,rep_pair] at hz

theorem dual_live (h : Apart A B) (hd : Cyclic (join A B).commutant Ω) (x : H) :
    left x ∈ Support.orbit (coupled h).commutant (left Ω) := by
  refine map_dense_orbit hd left.continuous (Support.orbit (coupled h).commutant (left Ω)).isClosed ?_ x
  intro a ha
  have hz := Support.orbit_mem _ (left Ω) (left_dual h ha)
  rwa [block_left] at hz

theorem dual_copy (h : Apart A B) (hd : Cyclic (join A B).commutant Ω) (x : Product H) :
    right x ∈ Support.orbit (coupled h).commutant (right (pair Ω Ω)) := by
  refine right_orbit (hd.mono (anti (le_join_left A B))) (hd.mono (anti (le_join_right A B))) ?_ x
  intro a ha b hb
  have hz := Support.orbit_mem _ (right (pair Ω Ω)) (right_dual h ha hb)
  rwa [block_right,rep_pair] at hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
