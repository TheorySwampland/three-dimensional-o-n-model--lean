module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Many

/-! Extract the two pairs of each color from the general list estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Classical
variable {A : Finset Site} {s L : ℕ} {ω ρ : BondState A} {w : Pick}
    {μ : ProbabilityMeasure (SpinConfiguration 2)} {δ : ℝ}

def four (w : Pick) : Schedule :=
  [(0,w (0,false,false),w (0,false,true)), (0,w (0,true,false),w (0,true,true)),
   (1,w (1,false,false),w (1,false,true)), (1,w (1,true,false),w (1,true,true))]

theorem Matched.links (h : Matched w ω) : Links ω (four w) := by
  simp [four, Links, (h 0).1, (h 1).1, (h 0).2, (h 1).2]

theorem four_ends (hw : w ∈ choices s L ρ) :
    ∀ a ∈ four w, a.2.1 ∈ cubeWall s ∧ a.2.2 ∈ cubeWall L := by
  have hm (i : Fin 2) (b : Bool) :
      w (i,b,false) ∈ cubeWall s ∧ w (i,b,true) ∈ cubeWall L := by
    have hx : w (i,b,false) ∈ active ρ i s (2*s) := Fintype.mem_piFinset.mp hw (i,b,false)
    have hy : w (i,b,true) ∈ active ρ i L (L/2) := Fintype.mem_piFinset.mp hw (i,b,true)
    exact ⟨(active_reaches hx).1, (active_reaches hy).1⟩
  intro a ha
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> exact hm _ _

theorem Many.pairEstimate (h : Many μ A s L δ) : PairEstimate μ A s L δ := by
  intro ρ w hw
  refine le_trans ?_ (h ρ (four w) (four_ends hw))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => weight_nonneg _ ω)
  intro ω hω
  exact Finset.mem_filter.mpr ((Finset.mem_filter.mp hω).imp_right Matched.links)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
