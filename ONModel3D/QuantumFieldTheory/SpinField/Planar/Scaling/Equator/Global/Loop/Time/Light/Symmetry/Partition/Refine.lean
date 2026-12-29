module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Partition.Definition
public import Mathlib.Data.Fintype.BigOperators

/-! Finite common refinements of projection partitions in an abelian algebra. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry.Partition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : VonNeumannAlgebra H}

local notation "Op" => H →L[ℂ] H

/-- The one-part partition of the identity. -/
def trivial (T : VonNeumannAlgebra H) : Partition T where
  I := Unit
  finite := inferInstance
  proj := fun _ => 1
  mem := fun _ => one_mem T
  star := fun _ => IsStarProjection.one _
  orth := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  sum := by simp

/-- A projection and its complement form a partition. -/
def binary (e : Op) (he : e ∈ T) (hp : IsStarProjection e) : Partition T where
  I := Bool
  finite := inferInstance
  proj b := if b then e else 1 - e
  mem := by
    intro b
    cases b <;> simp [he, sub_mem (one_mem T) he]
  star := by
    intro b
    cases b <;> simp [hp, hp.one_sub]
  orth := by
    intro b c h
    cases b <;> cases c <;> simp_all [hp.mul_one_sub_self, hp.one_sub_mul_self]
  sum := by rw [Fintype.sum_bool]; simp

/-- Multiplying the projections pairwise refines both partitions. -/
def refinement (ht : T ≤ T.commutant) (p q : Partition T) : Partition T where
  I := p.I × q.I
  finite := inferInstance
  proj a := p.proj a.1 * q.proj a.2
  mem a := mul_mem (p.mem a.1) (q.mem a.2)
  star a := (p.star a.1).mul (q.star a.2)
    (VonNeumannAlgebra.mem_commutant_iff.mp (ht (q.mem a.2)) _ (p.mem a.1))
  orth := by
    intro a b hab
    have hc : Commute (q.proj a.2) (p.proj b.1) :=
      VonNeumannAlgebra.mem_commutant_iff.mp (ht (p.mem b.1)) _ (q.mem a.2)
    rw [hc.mul_mul_mul_comm]
    by_cases h : a.1 = b.1
    · rw [q.orth _ _ (fun h₂ => hab (Prod.ext h h₂)), mul_zero]
    · rw [p.orth _ _ h, zero_mul]
  sum := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, q.sum, mul_one, p.sum]

/-- Pulling coefficients back from the first partition preserves the represented operator. -/
theorem refinement_left (ht : T ≤ T.commutant) (p q : Partition T) (B : p.I → Op) :
    ∑ a : (refinement ht p q).I, (refinement ht p q).proj a * B a.1 =
      ∑ a, p.proj a * B a := by
  change ∑ a : p.I × q.I, (p.proj a.1 * q.proj a.2) * B a.1 = _
  simp only [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum, q.sum, mul_one]

/-- Pulling coefficients back from the second partition preserves the represented operator. -/
theorem refinement_right (ht : T ≤ T.commutant) (p q : Partition T) (B : q.I → Op) :
    ∑ a : (refinement ht p q).I, (refinement ht p q).proj a * B a.2 =
      ∑ a, q.proj a * B a := by
  change ∑ a : p.I × q.I, (p.proj a.1 * q.proj a.2) * B a.2 = _
  simp only [Fintype.sum_prod_type_right, ← Finset.sum_mul, p.sum, one_mul]

/-- Finitely many partitions have a single refinement preserving sums of coefficients. -/
theorem common {ι : Type*} [Fintype ι] (ht : T ≤ T.commutant) (p : ι → Partition T) :
    ∃ q : Partition T, ∀ i, ∃ f : q.I → (p i).I, ∀ B : (p i).I → Op,
      ∑ a, q.proj a * B (f a) = ∑ a, (p i).proj a * B a := by
  classical
  have h (s : Finset ι) : ∃ q : Partition T, ∀ i ∈ s, ∃ f : q.I → (p i).I,
      ∀ B : (p i).I → Op, ∑ a, q.proj a * B (f a) = ∑ a, (p i).proj a * B a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨trivial T, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨refinement ht (p i) q, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        exact ⟨Prod.fst, refinement_left ht (p i) q⟩
      · obtain ⟨f, hf⟩ := hq j hj
        refine ⟨fun a => f a.2, fun B => ?_⟩
        exact (refinement_right ht (p i) q (B ∘ f)).trans (hf B)
  obtain ⟨q, hq⟩ := h Finset.univ
  exact ⟨q, fun i => hq i (Finset.mem_univ i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry.Partition
