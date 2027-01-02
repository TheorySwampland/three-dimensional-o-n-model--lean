module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Row

/-! Reserve half the tolerance for replacing the restored values on every level of a sufficiently large arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Live

open Critical NonGaussian Filter MeasureTheory Network
open Clock (Fund)
open Flow.Mark (Book)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D₀ A₀ C b₀ G β : ℝ} {B d : ℕ}

def half (a : Fund ν b D₀ A₀ C b₀ B) : Fund ν b D₀ A₀ C b₀ B :=
  { a with
    η := a.η/2
    small := half_pos a.small
    inside := by
      rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right a.inside zero_le_two).trans
        (half_le_self (half_pos a.slack.positive).le)
    outside := by
      rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right a.outside zero_le_two).trans
        (half_le_self (half_pos a.slack.positive).le) }

theorem allowance (a : Fund ν b D₀ A₀ C b₀ B) (G : ℝ) (hβ : 0 < β) (hd : 1 ≤ d) :
    ∀ᶠ j : ℕ in atTop, G * ((j:ℝ)^d)^(-β) ≤ a.η/2 := by
  have hp : Tendsto (fun j : ℕ => (j:ℝ)^d) atTop atTop :=
    (tendsto_pow_atTop (Nat.ne_of_gt hd)).comp tendsto_natCast_atTop_atTop
  have ht := ((tendsto_rpow_neg_atTop hβ).comp hp).const_mul G
  exact ht.eventually_le_const (by rw [mul_zero]; exact half_pos a.small)

theorem spend (a : Fund ν b D₀ A₀ C b₀ B) {j i : ℕ} {F : Flow.Frame κ} {r : Spacing}
    (hG : 0 ≤ G) (hβ : 0 < β) (hj : 1 ≤ j)
    (h : G * ((j:ℝ)^d)^(-β) ≤ a.η/2) (hl : (j:ℝ)^d ≤ (Layout.level F.ratio r i).val) :
    (half a).η + Record.tolerance F r i G β ≤ a.η := by
  have hp : 0 < (j:ℝ)^d := pow_pos (zero_lt_one.trans_le (Nat.one_le_cast.mpr hj)) _
  have he : Record.tolerance F r i G β ≤ a.η/2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp hl
      (neg_nonpos.mpr hβ.le)) hG).trans h
  exact (add_le_add (le_refl (a.η/2)) he).trans_eq (add_halves _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Live
end
