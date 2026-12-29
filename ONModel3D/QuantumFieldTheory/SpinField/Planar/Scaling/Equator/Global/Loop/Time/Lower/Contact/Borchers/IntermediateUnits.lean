module

public import UniqueCFT.Entropy.TypeI.Transport
public import UniqueCFT.Entropy.Planar.Matrix

/-! A full finite or countable system of matrix units generates an approximable algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open Filter Set TopologicalSpace
open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.TypeI UniqueCFT.Entropy.Planar
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I : Type}

def unitAlgebra (u : Units H I) : VonNeumannAlgebra H :=
  (Planar.dual (range fun p : I × I => u.e p.1 p.2)).commutant

theorem unitAlgebra_mem (u : Units H I) (i j : I) : u.e i j ∈ unitAlgebra u := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro x hx
  exact ((Planar.mem_dual.mp hx) _ (.inl ⟨(i,j),rfl⟩)).symm

theorem unitAlgebra_dual (u : Units H I) (x : H →L[ℂ] H) :
    x ∈ (unitAlgebra u).commutant ↔ u.Invariant x := by
  rw [unitAlgebra,VonNeumannAlgebra.commutant_commutant,Planar.mem_dual]
  constructor
  · intro hx i j
    exact (hx _ (.inl ⟨(i,j),rfl⟩)).symm
  · intro hx y hy
    rcases hy with hy | hy
    · obtain ⟨⟨i,j⟩,rfl⟩ := hy
      exact (hx i j).symm
    · obtain ⟨⟨i,j⟩,he⟩ := (show star y ∈ range (fun p : I × I => u.e p.1 p.2) from hy)
      have hy' : y = u.e j i := by rw [← star_star y,← he,u.adj]
      rw [hy']
      exact (hx j i).symm

theorem unitAlgebra_le (u : Units H I) {S : VonNeumannAlgebra H}
    (hs : ∀ i j, u.e i j ∈ S) : unitAlgebra u ≤ S := by
  have hc : S.commutant ≤ (unitAlgebra u).commutant := by
    intro x hx
    exact (unitAlgebra_dual u x).mpr fun i j =>
      (VonNeumannAlgebra.mem_commutant_iff.mp hx _ (hs i j)).symm
  simpa only [VonNeumannAlgebra.commutant_commutant] using anti hc

private theorem unit_mul (u : Units H I) [DecidableEq I] (i j k l : I) :
    u.e i j * u.e k l = if j = k then u.e i l else 0 := by
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl]
    exact u.mul i j l
  · rw [ite_eq_right h]
    exact u.zero i j k l h

theorem unitAlgebra_finite [Nontrivial H] [Fintype I] [DecidableEq I] [Nonempty I]
    (u : Units H I) : Approximable (unitAlgebra u) := by
  have ht : ∑ i, u.e i i = (1 : H →L[ℂ] H) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply,one_apply_eq_self]
    exact (hasSum_fintype _).unique (u.total x)
  obtain ⟨F,hF,hf,hmem⟩ :=
    Planar.factor_of_units u.e (unitAlgebra_mem u) u.adj (unit_mul u) ht
  rw [le_antisymm (unitAlgebra_le u hmem) hF]
  exact hf.approximable

theorem unitAlgebra_countable [Nontrivial H] [SeparableSpace H]
    (u : Units H ℕ) : Approximable (unitAlgebra u) := by
  let m : Planar.CountableMatrix (unitAlgebra u) :=
    { e := u.e
      mem := unitAlgebra_mem u
      star_unit := u.adj
      mul_unit := unit_mul u
      total := fun x => by simpa only [sum_apply] using (u.total x).tendsto_sum_nat
      p := fun _ => 0
      p_mem := fun _ => zero_mem _
      proj := fun _ => ⟨by simp [IsIdempotentElem],by simp [IsSelfAdjoint]⟩
      commute := fun _ _ => Commute.zero_left _
      central := fun _ _ _ => Commute.zero_left _
      generated := fun x hx _ => (unitAlgebra_dual u x).mpr fun i j => (hx i j).symm }
  exact m.approximable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
