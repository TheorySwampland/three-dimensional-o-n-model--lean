module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Series.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Series.Mark

/-! A summable positive table controls any signed insertion dominated
coefficient by coefficient, including the cases with marked arrows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

variable {I : Type} [Fintype I] {v : I → ℝ} {F G : Payoff I}

theorem abs_mix_le_of_le (hG : SummableAt |v| G) (h : ∀ a b, |F a b| ≤ G a b) :
    |mix v F| ≤ mix |v| G :=
  (abs_mix_le v F).trans (mix_mono (abs_nonneg v)
    (hG.mono fun a b => (abs_abs _).le.trans (h a b)) hG h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
