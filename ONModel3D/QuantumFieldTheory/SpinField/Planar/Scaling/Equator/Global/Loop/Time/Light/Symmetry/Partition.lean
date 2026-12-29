module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Partition.Algebra
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Clip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Density

/-! Simultaneous bounded approximation on a single finite central projection partition. -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T A : VonNeumannAlgebra H}

local notation "Op" => H →L[ℂ] H

private theorem mem_double_centralizer (ht : T ≤ T.commutant) (ha : A ≤ T.commutant)
    {X : Op} (hx : X ∈ join A T) :
    X ∈ (Partition.algebra A ht ha : Set Op).centralizer.centralizer := by
  apply Set.mem_centralizer_iff.mpr
  intro Y hY
  have hYA : Y ∈ A.commutant := by
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro B hB
    exact Set.mem_centralizer_iff.mp hY B (Partition.mem_algebra_of_mem ht ha hB)
  have hYT : Y ∈ T.commutant := projection_generate T Y (by
    intro e he hp
    exact (Set.mem_centralizer_iff.mp hY e (Partition.mem_algebra_of_projection ht ha he hp)).symm)
  have hYjoin : Y ∈ (join A T).commutant := by
    rw [commutant_join]
    exact ⟨hYA, hYT⟩
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hYjoin X hx).symm

private theorem partition_one (ht : T ≤ T.commutant) (ha : A ≤ T.commutant)
    {X : Op} (hx : X ∈ join A T) (Ω : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : Partition T) (C : p.I → Op), (∀ a, C a ∈ A ∧ ‖C a‖ ≤ ‖X‖ + 1) ∧
      ‖(∑ a, p.proj a * C a) Ω - X Ω‖ ≤ ε := by
  classical
  let K := ‖X‖ + 1
  have hk : ‖X‖ < K := lt_add_of_pos_right _ zero_lt_one
  have hK : 0 < K := (norm_nonneg X).trans_lt hk
  obtain ⟨Y, hY, hn, he⟩ :=
    Lower.Duality.complex_bounded (Partition.algebra A ht ha) X
      (mem_double_centralizer ht ha hx) hk {Ω} hε
  obtain ⟨p, B, hB, hsum⟩ : ∃ (p : Partition T) (B : p.I → Op),
      (∀ a, B a ∈ A) ∧ ∑ a, p.proj a * B a = Y := hY
  have hcorner (a : p.I) : ‖B a * p.proj a‖ ≤ K := calc
    _ = ‖Y * p.proj a‖ := by rw [← hsum, Partition.sum_mul_proj ha p B hB]
    _ ≤ ‖Y‖ * ‖p.proj a‖ := norm_mul_le _ _
    _ ≤ ‖Y‖ := mul_le_of_le_one_right (norm_nonneg _) (p.star a).norm_le
    _ ≤ K := hn
  have hsymm : T ≤ A.commutant := Apart.symm ha
  choose C hC hCn hCe using fun a =>
    clip A (B a) (p.proj a) (hB a) (hsymm (p.mem a)) (p.star a) hK (hcorner a)
  refine ⟨p, C, fun a => ⟨hC a, hCn a⟩, ?_⟩
  have hs : ∑ a, p.proj a * C a = ∑ a, p.proj a * B a := by
    apply Finset.sum_congr rfl
    intro a _
    rw [VonNeumannAlgebra.mem_commutant_iff.mp (ha (hC a)) _ (p.mem a), hCe a,
      VonNeumannAlgebra.mem_commutant_iff.mp (hsymm (p.mem a)) _ (hB a)]
  rw [hs, hsum]
  exact he Ω (Finset.mem_singleton_self Ω)

/-- A finite family of local operators can be approximated on the same vector by
uniformly bounded local coefficients on a common central projection partition. -/
theorem partition_select {ι : Type*} [Fintype ι] (T : VonNeumannAlgebra H)
    (ht : T ≤ T.commutant) (A : ι → VonNeumannAlgebra H) (ha : ∀ i, A i ≤ T.commutant)
    (X : ι → Op) (hx : ∀ i, X i ∈ join (A i) T) (Ω : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : Partition T) (B : ι → p.I → Op),
      (∀ i a, B i a ∈ A i ∧ ‖B i a‖ ≤ ‖X i‖ + 1) ∧
      ∀ i, ‖(∑ a, p.proj a * B i a) Ω - X i Ω‖ ≤ ε := by
  classical
  choose p C hC hε' using fun i => partition_one ht (ha i) (hx i) Ω hε
  obtain ⟨q, hq⟩ := Partition.common ht p
  choose f hf using hq
  refine ⟨q, fun i a => C i (f i a), fun i a => hC i (f i a), ?_⟩
  intro i
  rw [hf i (C i)]
  exact hε' i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
