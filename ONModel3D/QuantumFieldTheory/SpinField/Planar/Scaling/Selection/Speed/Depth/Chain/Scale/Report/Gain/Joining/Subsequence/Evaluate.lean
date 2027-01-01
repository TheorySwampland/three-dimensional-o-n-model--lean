module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Field

/-! A displacement controlled only on the smaller filter is
clipped outside its good set. The resulting test obeys the same
bound everywhere, including where the comparison scale is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Asymptotics Meet Series
open scoped Classical Topology

variable {ι X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l g : Filter ι} {w : ι → ℝ}

namespace Move

omit [NormedSpace ℝ X] in
private theorem clip {y : ι → X} (h : y =O[l] w) (g : Filter ι) :
    ∃ z : ι → X, z =O[g] w ∧ z =ᶠ[l] y := by
  obtain ⟨C,hC,hb⟩ := h.exists_nonneg
  let z := fun i => if ‖y i‖ ≤ C * ‖w i‖ then y i else 0
  refine ⟨z,IsBigO.of_bound C (.of_forall fun i => ?_),?_⟩
  · unfold z
    split
    · assumption
    · rw [norm_zero]
      exact mul_nonneg hC (norm_nonneg _)
  · exact hb.bound.mono fun _ hi => ite_eq_left hi

theorem Evaluates.weaken {p : Family ι X E} {q : Family ι X F} {W : E → F}
    (h : Evaluates g w p W q) (hl : l ≤ g) : Evaluates l w p W q := by
  refine ⟨h.bounded.weaken hl,?_⟩
  intro y hy
  obtain ⟨z,hz,he⟩ := clip hy (g ×ˢ ⊤)
  intro N
  filter_upwards [h.value z hz N] with m hm
  refine (hm.mono (Filter.prod_mono_left _ hl)).congr' ?_ .rfl
  filter_upwards [he] with i hi
  simp only [values,Meet.jet,hi]

end Move

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
end
