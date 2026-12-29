module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Definition

/-! Resolving each time-end matrix into rank-one terms preserves the column budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix

variable {X I : Type} [Fintype X] [Fintype I]

def Rank (A : X → Matrix I I ℝ) (b : ℝ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (c : L → ℝ) (u : L → X → ℝ) (v w : L → I → ℝ),
    (∀ l, 0 ≤ c l) ∧ (∑ l, c l) ≤ b ∧ (∀ l, ∑ x, (u l x)^2 ≤ 1) ∧
    (∀ l, ∑ i, (v l i)^2 ≤ 1) ∧ (∀ l, ∑ i, (w l i)^2 ≤ 1) ∧
    (∀ x, A x = ∑ l, (c l * u l x) • vecMulVec (v l) (w l))

theorem Separate.rank [DecidableEq I] {A : X → Matrix I I ℝ} {b : ℝ}
    (ha : Separate A traceUnit b) : Rank A b := by
  obtain ⟨L,_,c,u,M,hc,hcost,hu,hM,hA⟩ := ha
  choose d v w hd hdMass hv hw hExp using fun l => spectrum (M l)
  refine ⟨L × I,inferInstance,fun p => c p.1 * d p.1 p.2,fun p => u p.1,
    fun p => v p.1 p.2,fun p => w p.1 p.2,
    fun p => mul_nonneg (hc p.1) (hd p.1 p.2),?_,fun p => hu p.1,
    fun p => hv p.1 p.2,fun p => hw p.1 p.2,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,hdMass]
    exact (Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (hc l) (hM l)).trans hcost
  · intro x
    rw [hA x,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hExp l,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul,mul_right_comm (c l) (u l x) (d l i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
