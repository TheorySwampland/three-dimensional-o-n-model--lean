module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Rate

/-! Take one geometric envelope for every price and box from analyticity of the whole-space table at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow MeasureTheory
open Network.Volume (Space ball_volume unitVolume unitVolume_pos)
open Acceleration.Support (Carrier Fiber)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open QFTInfra.Foundation (Point radius)
open scoped Classical Topology ENNReal

variable {κ : Type} {F : Frame κ} {u r : ℝ} {m : ℕ}
    (hf : 1 ≤ F.protect) (hu : u ≤ 1)

open Residue (Expands)
variable {η : Wide} (o : F.Tables) (y : ℝ → Table.Map F.Tone)
local notation "f₀" => Acceleration.Start.Transfer.RealArc.sample F o η y

theorem uniform_slice (r : ℝ) (hs : AnalyticAt ℝ f₀ 0) :
    ∃ C ≥ (1:ℝ), ∀ (m : ℕ) (a : Wide) (j : ℕ),
      ‖slice hf hu o y r (box m) η a j‖ ≤ C^((box m).card+j) := by
  obtain ⟨C,hC,hb⟩ := Acceleration.Start.Realization.Estimate.ray_bound hs
  have h₁ := siteRate_one F r η
  have h₂ := zero_le_one.trans h₁
  refine ⟨siteRate F r η * C,one_le_mul_of_one_le_of_one_le h₁ hC,fun m a j => ?_⟩
  have hn : 1 ≤ (box m).card := Finset.card_pos.mpr
    ⟨0,Critical.mem_box_norm.mpr (by simp)⟩
  rw [slice,mul_pow]
  refine (box_lift hf hu η a _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (pow_nonneg h₂ _))
  · exact pow_le_pow_right₀ h₁ (Nat.le_add_right ..)
  exact (hb j).trans (pow_le_pow_right₀ hC (Nat.add_le_add_right hn _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
