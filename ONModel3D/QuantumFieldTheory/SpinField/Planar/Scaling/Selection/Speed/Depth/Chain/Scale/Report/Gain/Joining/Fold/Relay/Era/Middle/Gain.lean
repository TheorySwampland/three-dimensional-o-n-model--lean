module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Allowance

/-! Reserve the short-arm window from the desired accuracy, then absorb the two independent errors by increasing the depth multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Filter Asymptotics Meet Network Real
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {j b J C d D M k q : ℕ} {v : ℤ}
    {w : ℕ → ℝ} {l : Filter ℕ} {G L δ σ χ W ρ A : ℝ}



def loss (ρ H : ℝ) (w : ℕ → ℝ) (b D s : ℕ) :=
  2*exp (-1*depth w D s) + exp (H*Meet.window w s)*ρ^(2*depth w b s)

theorem gain (hw : PositiveScale l w) (hρ : 0 < ρ) (hd : ρ < 1) (H : ℝ) (M : ℕ) :
    ∀ᶠ b in atTop, ∀ᶠ D in atTop, ∀ᶠ s in l, loss ρ H w b D s ≤ w s ^ M := by
  filter_upwards [hw.gain (neg_pos.mpr (Real.log_neg hρ hd)) H (M+1)] with b hb
  filter_upwards [hw.decay zero_lt_one (lower_depth w) (M+1)] with D hD
  have ht := Window.absorb hw ((hD.add hD).add hb)
  filter_upwards [ht] with s hs
  have hp : exp (H*Meet.window w s)*ρ^(2*depth w b s) ≤
      exp (H*Meet.window w s - -log ρ * depth w b s) := by
    rw [sub_eq_add_neg,neg_mul,neg_neg,Real.exp_add,mul_comm (log ρ),
      Real.exp_natCast_mul,Real.exp_log hρ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hd.le (by omega))
      (Real.exp_pos _).le
  rw [loss,two_mul]
  exact (add_le_add (le_refl _) hp).trans ((Real.le_norm_self _).trans hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
