module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Partition.Refine
public import UniqueCFT.Entropy.WordAlgebra
import Mathlib.Algebra.Star.BigOperators

/-! Operators with finitely many coefficients on a central projection partition. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry.Partition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T A : VonNeumannAlgebra H}

local notation "Op" => H →L[ℂ] H

/-- Multiplication by one of the partition projections selects its coefficient. -/
theorem sum_mul_proj (ha : A ≤ T.commutant) (p : Partition T)
    (B : p.I → Op) (hB : ∀ a, B a ∈ A) (a : p.I) :
    (∑ j, p.proj j * B j) * p.proj a = B a * p.proj a := by
  classical
  have hc (j : p.I) : Commute (B j) (p.proj a) :=
    (VonNeumannAlgebra.mem_commutant_iff.mp (ha (hB j)) _ (p.mem a)).symm
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [(hc a).right_comm, (p.star a).isIdempotentElem.eq, (hc a).eq]
  · intro j _ hj
    rw [(hc j).right_comm, p.orth _ _ hj, zero_mul]

private theorem sum_mul_sum (ha : A ≤ T.commutant) (p : Partition T)
    (B C : p.I → Op) (hB : ∀ a, B a ∈ A) :
    (∑ a, p.proj a * B a) * (∑ a, p.proj a * C a) =
      ∑ a, p.proj a * (B a * C a) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hc : Commute (B a) (p.proj a) :=
    (VonNeumannAlgebra.mem_commutant_iff.mp (ha (hB a)) _ (p.mem a)).symm
  rw [← mul_assoc, sum_mul_proj ha p B hB, hc.eq, mul_assoc]

/-- The star algebra of finite projection sums with coefficients in the commuting algebra. -/
def algebra (A : VonNeumannAlgebra H) (ht : T ≤ T.commutant) (ha : A ≤ T.commutant) :
    StarSubalgebra ℂ Op where
  carrier := {Y | ∃ (p : Partition T) (B : p.I → Op), (∀ a, B a ∈ A) ∧
    ∑ a, p.proj a * B a = Y}
  add_mem' := by
    rintro _ _ ⟨p, B, hB, rfl⟩ ⟨q, C, hC, rfl⟩
    refine ⟨refinement ht p q, fun a => B a.1 + C a.2,
      fun a => add_mem (hB a.1) (hC a.2), ?_⟩
    simp only [mul_add, Finset.sum_add_distrib, refinement_left, refinement_right]
  mul_mem' := by
    rintro _ _ ⟨p, B, hB, rfl⟩ ⟨q, C, hC, rfl⟩
    let r := refinement ht p q
    refine ⟨r, fun a => B a.1 * C a.2, fun a => mul_mem (hB a.1) (hC a.2), ?_⟩
    rw [← refinement_left ht p q B, ← refinement_right ht p q C]
    exact (sum_mul_sum ha r (B ∘ Prod.fst) (C ∘ Prod.snd) (fun a => hB a.1)).symm
  algebraMap_mem' := by
    intro z
    refine ⟨trivial T, fun _ => algebraMap ℂ Op z,
      fun _ => A.toStarSubalgebra.algebraMap_mem z, ?_⟩
    change ∑ _ : Unit, (1 : Op) * algebraMap ℂ Op z = algebraMap ℂ Op z
    simp
  star_mem' := by
    rintro _ ⟨p, B, hB, rfl⟩
    refine ⟨p, fun a => Star.star (B a), fun a => star_mem (hB a), ?_⟩
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [star_mul, (p.star a).isSelfAdjoint.star_eq]
    exact VonNeumannAlgebra.mem_commutant_iff.mp (ha (star_mem (hB a))) _ (p.mem a)

/-- The coefficient algebra embeds in the algebra of finite projection sums. -/
theorem mem_algebra_of_mem (ht : T ≤ T.commutant) (ha : A ≤ T.commutant) {B : Op}
    (hB : B ∈ A) : B ∈ algebra A ht ha := by
  refine ⟨trivial T, fun _ => B, fun _ => hB, ?_⟩
  change ∑ _ : Unit, (1 : Op) * B = B
  simp

/-- Every projection in the abelian algebra is a finite projection sum. -/
theorem mem_algebra_of_projection (ht : T ≤ T.commutant) (ha : A ≤ T.commutant)
    {e : Op} (he : e ∈ T) (hp : IsStarProjection e) : e ∈ algebra A ht ha := by
  refine ⟨binary e he hp, fun b : Bool => if b then 1 else 0, ?_, ?_⟩
  · intro b
    cases b <;> simp
  · change ∑ b : Bool, (if b then e else 1 - e) * (if b then 1 else 0) = e
    rw [Fintype.sum_bool]
    simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry.Partition
