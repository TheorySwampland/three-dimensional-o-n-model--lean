module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Word

/-! The same coefficient bound holds when the vector and the letters come from the curve evaluated at the specified real price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber)
open Acceleration.Start (Source)
open Acceleration.Start.Transfer.RealArc (sample)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (Displays onChart initial_sum)
open scoped Classical Topology

variable {κ V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ b : Wide} {X : Finset Site} {B r u : ℝ}
    (D : Bare F u r X η θ B) (S : Source F u r θ V) (v : V)
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (c : ↥X → A)
    (ha : η.val < b.val) (hb : b.val < θ.val)
    (hf : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (y : ℝ → Table.Map F.Tone)
    {t : ℝ}

local notation "L₀" => slice hf hu o y r X η
local notation "D₀" => tighten (marked D) ha hb
local notation "μ" => labelledSource S v J U W t c
local notation "V₀" => markedChart hf hu o y r X η
set_option maxHeartbeats 1200000

variable [Fintype A] {K₁ K₂ C L : ℝ}

theorem cost_estimate (hd : D.Natural) (ht : t ≠ 0)
    (hr : Precision.Seed.Rows S J U W K₁ K₂ t) (hX : X.Nonempty)
    (hK : Precision.Seed.allowance θ (K₁+K₂) ≤ B)
    (hv : ‖v‖ ≤ L * ‖t‖) (hc : max B (max 1 L) ≤ C)
    (hc' : wordRate b θ B L ≤ C)
    (hh : ∀ a j, ‖L₀ a j‖ ≤ C^(X.card+j)) (n : ℕ) :
    ‖cost D S v J U W c ha hb hf hu o y t n‖ ≤
      ((n:ℝ)+2) * (|t|^n * C^(2*X.card+n)) := by
  have hn := closed_natural (marked_closed D hd)
  have hs := slice_scaled hf hu o y D
  have h₁ := D.one.trans (le_max_left B (max 1 L))
  have hx := labelled_bound S v J U W t c hr hX ht hv (hK.trans (le_max_left ..)) (le_max_right ..)
  refine order_bound ((marked D).closed_tighten hn ha hb) (scaled_tighten hs ha hb)
    (residual_scale hn hs ha hb) (residual_difference hn hs ha hb)
    (zero_le_one.trans (h₁.trans hc)) ?_ ?_ hh t n
  · exact fun i => (hx i).trans (pow_le_pow_left₀ (zero_le_one.trans h₁) hc _)
  intro i
  have hh' : (D₀).majorant (max B (max 1 L)) ≤ C := hc'
  have he := (D₀).reverse_bound (μ) h₁ hx i
  rw [← pow_add] at he
  exact he.trans (pow_le_pow_left₀ (zero_le_one.trans ((D₀).majorant_one h₁)) hh' _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
