module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Form.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Result

/-! The pointwise lower bound for the square of the weighted divergence on
the physical pendant model. See anisotropy/virtual.md (7), center/weaker.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form

open MeasureTheory Moderate Elliptic
open scoped ContDiff

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s : ℝ} {a b c : Fin N} {w : T → ℝ}

theorem hL (hβ : 0 ≤ β) (p : Site →+ T) (hab : a ≠ b) (hbc : b ≠ c)
    (hs : 0 ≤ s) (h : ℝ) (S : Finset T) (hw : ∀ i, 0 ≤ w i)
    (ψ : (S → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (ξ : S → ℝ) :
    let ν := Record.law (pendantAction β p a b s h)
    let ρ := Noise.density S ν (Weak.axis Sum.inr c)
    let A := Weak.A S ν Sum.inr b c w
    ∑ i, ∑ j, Divergence.term (q β p a b s h c S w i j) i j ψ ξ ≤
      ρ ξ * L ρ A ψ ξ ^ 2 := by
  refine of_test hβ p hab s h c S w ψ hψ ξ ?_
  exact Wick.test_le (Pivot.J_symm β p) (Pivot.J_nonneg hβ p) (Pivot.B_psd a b hs)
    (g := Pivot.g β p a b s h) (C := Pivot.C β p a b s h) (fun _ => rfl)
    (Pivot.C_pos β p a b s h) (Pivot.g_smooth β p a b s h) (Pivot.g_flat β p a b s h)
    (h := Pivot.u a h) (Pivot.u_other hab h) (Pivot.lift_nonneg hw) hbc Sum.inr S ξ
    (fun i => D i (D i ψ) ξ) (fun i => D i ψ ξ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form
end
