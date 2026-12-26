module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.External

/-! A row and a support test on the horizontal graph suffice for the
signed truncation. The numerator is not divided by any possibly
divergent comparison vacuum in the proof. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Graph I E}
    {v w a b : I → ℝ} {L u : ℝ} {S : I → I → Prop}
    {d : ℕ} {p n s t : I → ℕ}

theorem Schedule.truncate (h : Schedule g |v| |w| a b L u S)
    (he : External |v| |w| S d p n s t) :
    |counted g (v+w) p n s t - mass g w * Truncate.first g v w p n s t| ≤
      mass g (|v|+|w|) * price d (3*L) * (3*u)^2 *
        (Weight.prod a p * Weight.prod b n * Weight.prod b s * Weight.prod a t) := by
  obtain ⟨J,hJ⟩ := exists_screen g |v| |w| (abs_nonneg v) (abs_nonneg w)
  exact (h.control hJ).truncate (h.fits hJ he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain
