module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Match
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Reserve enough of the scalar contraction for the template error and the measured inverse at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

variable {M A₀ C b₀ q : ℝ} {B : ℕ}

structure Slack (κ : Type) [Fintype κ] (M A₀ C b₀ : ℝ) (B : ℕ) (q δ χ : ℝ) : Prop where
  positive : 0 < δ
  small : δ ≤ 1
  gram : (2*C+1)*(δ/2) + δ/2*(A₀+δ/2) ≤ χ
  last : 1+(2*(2*C+1))*A₀ + drag κ M C*δ ≤ 1+(2*(2*(C+1)+1))*(A₀+1)
  step : (B:ℝ)^(-b₀) + drag κ M C*δ ≤ q

theorem slack (κ : Type) [Fintype κ] {χ : ℝ} (hχ : 0 < χ)
    (hM : 0 ≤ M) (ha : 0 ≤ A₀) (hc : 0 ≤ C) (hr : (B:ℝ)^(-b₀) < q) :
    ∃ δ, Slack κ M A₀ C b₀ B q δ χ := by
  let y := min 1 (min χ (q - (B:ℝ)^(-b₀)))
  let z := 1 + drag κ M C + (2*C+1) + A₀ + 1
  have hw := drag_nonneg κ hM hc
  have hz : 1 ≤ z := by unfold z; linarith only [hw,hc,ha]
  have hz' := zero_lt_one.trans_le hz
  have hy : 0 < y := lt_min one_pos (lt_min hχ (sub_pos.mpr hr))
  let δ := y / z
  have hδ : 0 < δ := div_pos hy hz'
  have hs : δ ≤ 1 := (div_le_one hz').mpr ((min_le_left ..).trans hz)
  have hp : z*δ = y := mul_div_cancel₀ _ hz'.ne'
  have hu : drag κ M C*δ ≤ y :=
    (mul_le_mul_of_nonneg_right (show drag κ M C ≤ z by unfold z; linarith only [hc,ha])
      hδ.le).trans_eq hp
  refine ⟨δ,hδ,hs,?_,?_,?_⟩
  · refine le_trans (b := z*δ) ?_ (hp.trans_le ((min_le_right ..).trans (min_le_left ..)))
    unfold z
    linarith only [mul_le_mul_of_nonneg_right hs hδ.le,hδ,
      mul_nonneg hw hδ.le,mul_nonneg hc hδ.le,mul_nonneg ha hδ.le]
  · linarith only [hu.trans (min_le_left ..),hc,ha]
  linarith only [hu.trans ((min_le_right ..).trans (min_le_right ..))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
