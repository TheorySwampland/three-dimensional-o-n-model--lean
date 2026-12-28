module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Shell.Ambient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Shell.Witness

/-! The single-radius version. Only the ordinary comparison in the
specified window is used. In the separated lower estimate, the
axial value is retained until the final change of units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Shell

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Collision.Fusion (A B)
open Scaling.Collision.Fusion.Estimate (far H)
open NonGaussian Scaling.Thermal.Length.Ratio
open Critical.Drop (axial)

theorem volume {F c ρ : ℝ} (hρ : 0 ≤ ρ) (hh : ρ < 3) (hF : 1 ≤ F) (hc : 0 < c) :
    ∃ a > (0:ℝ), ∃ J L : ℕ, 16 ≤ L ∧ ∀ (β : Band) (j : ℕ), J ≤ j →
      let ν := freeState (β:ℝ)
      let s := (2:ℕ)^j
      c * A ν s ≤ axial ν s → Charge.Regular (B ν) (-ρ) F s →
      ∃ x ∈ box (s/4), a * (s:ℝ)^6 * (A ν s * B ν s) ≤
        ∑ u ∈ shell s, ∑ v ∈ shell s, H (freeLaw β (box (L*s))) x u v := by
  obtain ⟨δ,hδ,a,ha,J,hw⟩ := witnesses hρ hh hF
  obtain ⟨d,C,hC,h⟩ := Shell.ambient hρ hh hδ hF
  let b := a*c
  have hb : 0 < b := by unfold b; positivity
  let P := 2 * 17^6 * C / b
  have hp : 0 < P := by unfold P; positivity
  obtain ⟨L,_,hl⟩ := Remote.enlargement (show 0 < 2 * (C / (4 * P^2)) by positivity)
  refine ⟨b/2,half_pos hb,max J d,max 16 L,le_max_left ..,?_⟩
  intro β j hj ν s hg hr
  have hs : 0 < s := by unfold s; positivity
  have hm := h β j ((le_max_right ..).trans hj) hr
  refine hm.retain hs ⟨0,by simp [Critical.mem_box_norm]⟩ (Finset.Subset.refl _)
    hC hp (div_mul_cancel₀ _ hb.ne').symm (Nat.mul_le_mul_right s (le_max_left ..)) ?_ ?_
  · have e := hl _ (le_max_right 16 L) β s hs
    rw [Weak.level_sq (in_band β.property), mul_div_cancel_left₀ _ two_ne_zero] at e
    exact e
  have hv : 0 < B ν s := (Return.Active.band β).amplitude_pos _
  refine le_trans ?_ (hw β j ((le_max_left ..).trans hj) hr)
  have hh := mul_le_mul_of_nonneg_right hg (show 0 ≤ a * (s:ℝ)^6 * B ν s by positivity)
  unfold b
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Shell
end
