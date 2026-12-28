module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Leg

/-!
# Finite combinations of charges on magnetic legs

Each leg may have its own shrinking representative. The spectator at
the other end is fixed throughout the combination.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {n : ℕ → ℕ} {m : ℕ} {Q : Tests}

variable {Y : PointSource n} {x y : ℝ}

def Represents (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ : ℝ) {n : ℕ → ℕ} (Y : PointSource n) (x : ℝ) : Prop :=
  ∃ P : Split ν z Δ Y, x = P.value

namespace Represents

theorem zero : Represents ν z Δ Y 0 := by
  refine ⟨⟨0,Fin.elim0,Fin.elim0⟩, ?_⟩
  simp [Split.value]

theorem single (P : Leg ν z Δ Y) : Represents ν z Δ Y P.value := by
  refine ⟨⟨1,fun _ => 1,fun _ => P⟩, ?_⟩
  simp [Split.value]

theorem add (hx : Represents ν z Δ Y x) (hy : Represents ν z Δ Y y) :
    Represents ν z Δ Y (x+y) := by
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨T,rfl⟩ := hy
  refine ⟨⟨P.count + T.count, Fin.append P.weight T.weight, Fin.append P.leg T.leg⟩, ?_⟩
  simp only [Split.value, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem mul (hx : Represents ν z Δ Y x) (c : ℝ) : Represents ν z Δ Y (c*x) := by
  obtain ⟨P,rfl⟩ := hx
  refine ⟨⟨P.count,fun i => c*P.weight i,P.leg⟩, ?_⟩
  simp only [Split.value, Finset.mul_sum, mul_assoc]

theorem sum {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, Represents ν z Δ Y (x i)) :
    Represents ν z Δ Y (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (ν := ν) (z := z) (Δ := Δ) (Y := Y))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self ..)).add (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

end Represents

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive
end
