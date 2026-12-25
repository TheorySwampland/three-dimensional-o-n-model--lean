module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Definition

/-! Linearity of a four window form in its first variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

theorem form_sub_first (S : Form) (f f' g h k : Space → ℝ) :
    S (f - f') g h k = S f g h k - S f' g h k := by
  rw [sub_eq_add_neg f f',← neg_one_smul ℝ f']
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem form_smul_first (S : Form) (c : ℝ) (f g h k : Space → ℝ) :
    S (c • f) g h k = c * S f g h k := by
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
