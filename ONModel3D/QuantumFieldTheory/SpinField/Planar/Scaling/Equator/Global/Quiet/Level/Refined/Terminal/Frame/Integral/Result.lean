module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Integral.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For each fixed source a common radius and a single radial majorant pay both moving curvatures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Integral

open Real Set Filter MeasureTheory
open Tip (angleOf bend)
open Strong.Hinge (Paid Priced Average zone)
open Latitude (widths)
open scoped Topology NNReal ENNReal

variable {r u v l w L t X A B C h δ : ℝ} {e : Bool}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

theorem receipts (h : Priced x M l δ C) (hc : 0 ≤ C) (hl : 0 < l) (hd : 0 < δ) :
    ∃ t D : ℝ, 0 < D ∧ ∀ᶠ L in 𝓝[>] (0:ℝ),
      t ∈ Icc (10^16*L) Pivot.Tent.arm ∧ ∀ u v : ℝ, |u| ≤ 1/100 → |v| ≤ 1/100 → ∀ e : Bool,
      Receipt (fun r c => Toll x M (sign e (reading u r)) (sign e (reading v r)) L t c c)
        (D * weight L) := by
  let t := min l Pivot.Tent.arm
  have ht : 0 < t := lt_min hl (by norm_num [Pivot.Tent.arm,Pivot.Tent.outer])
  have hu : t ≤ 1 := (min_le_right ..).trans (by norm_num [Pivot.Tent.arm,Pivot.Tent.outer])
  have ha := ratio_pos ht
  refine ⟨t,1 + 20*C + 10*C*ratio t,by positivity,?_⟩
  filter_upwards [small hl hd ht] with L hs
  obtain ⟨hL,hL',ht',hp,hw⟩ := hs
  have hi : L ∈ Ioc (0:ℝ) 1 := ⟨hL.1,hL.2.trans (by norm_num)⟩
  refine ⟨⟨ht',min_le_right ..⟩,fun u v h₁ h₂ e => ?_⟩
  obtain ⟨g,hg,hg',hq⟩ := toll (chip_price h hc hL hL' hp)
    (full_price h hc hi ⟨ht,hu⟩ (min_le_left ..) hw) h₁ h₂ e
  exact ⟨g,hg,hg'.trans (by linarith only [weight_pos hi]),hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Integral
end
