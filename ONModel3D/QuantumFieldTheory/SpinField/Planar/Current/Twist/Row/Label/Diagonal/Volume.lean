module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Ambient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Upper

/-! A fixed-volume lower bound for the separated three-point sum
at a charge record. The integration over the mark window is already
removed. No bound on the clock of a weak external leg is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open XY
open Scaling.Collision.Fusion (A B)
open Scaling.Collision.Fusion.Estimate (H)
open Scaling.Thermal.Length.Ratio

theorem volume {D c F : ℝ} (hF : 1 ≤ F) (hc : 0 < c) (hd : Density D c) :
    ∃ a > (0:ℝ), ∃ J L : ℕ, 16 ≤ L ∧ ∀ (β : Band) (j : ℕ), J ≤ j → (2:ℝ)^j * m β ≤ D →
      let ν := freeState (β:ℝ)
      let s := (2:ℕ)^j
      NonGaussian.Charge.Regular (B ν) (-Mark.slope) F s →
      ∃ x ∈ box (s/4), a * (s:ℝ)^6 * (A ν s * B ν s) ≤
        ∑ u ∈ shell s, ∑ v ∈ shell s, H (freeLaw β (box (L*s))) x u v := by
  obtain ⟨δ,hδ,a,ha,J,h⟩ := retain_uniform hF hc hd
  obtain ⟨d,C,hC,hclock⟩ := ambient hδ hF
  obtain ⟨L,hL,hl⟩ := h C hC
  refine ⟨a,ha,max J d,L,hL,?_⟩
  intro β j hj hβ ν s hr
  exact hl β j ((le_max_left ..).trans hj) hβ hr _
    ⟨0,by simp [Critical.mem_box_norm]⟩ (Finset.Subset.refl _)
    (hclock β j ((le_max_right ..).trans hj) hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
