module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Disk

/-! Multiply the original, unnormalized price of each letter in one assignment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Metric Translation
open scoped Classical
variable {A : Type} [MeasurableSpace A] (Z₀ : Tilt A) {Y : Finset Site}
    {δ K : ℝ} {ξ : ℂ}

def priceWord (Y : Finset Site) (w : ↥Y → A) (ξ : ℂ) := ∏ i : ↥Y, Z₀.u i.val (w i) ξ

theorem priceWord_analytic (hd : Z₀.Disk δ K) (w : ↥Y → A) (hξ : ξ ∈ ball (0:ℂ) δ) :
    AnalyticAt ℂ (priceWord Z₀ Y w) ξ :=
  Finset.analyticAt_fun_prod _ fun _ _ => (hd.smooth _ _).analyticOnNhd isOpen_ball _ hξ

theorem priceWord_bound (hd : Z₀.Disk δ K) (w : ↥Y → A) (hξ : ξ ∈ ball (0:ℂ) δ) :
    ‖priceWord Z₀ Y w ξ‖ ≤ (K * ‖ξ‖)^Y.card := by
  rw [priceWord,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hd.bound i.val (w i) ξ hξ)).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_coe]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
