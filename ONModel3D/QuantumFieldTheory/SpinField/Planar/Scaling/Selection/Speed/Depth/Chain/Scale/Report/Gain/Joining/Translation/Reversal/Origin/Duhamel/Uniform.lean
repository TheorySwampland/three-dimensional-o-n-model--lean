module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Tail

/-! Choose all coefficient and summation estimates before fixing the size of the observed box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Filter Finset Network Network.Flow
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u : ℝ}
    (hf : 1 ≤ F.protect) (hu : u ≤ 1)
    (o : F.Tables) (y : ℝ → Table.Map F.Tone)
    {η : Wide}

local notation "T₀" => Acceleration.Start.Transfer.RealArc.sample F o η y

def Window (r : ℝ) (η b θ : Wide) (A : Type) [Fintype A] (B L : ℝ) (d : ℕ) (t : ℝ) : Prop :=
  wordRate b θ B L * |t| ≤ 1/2 ∧
  (∀ N : ℕ, (Summable fun j => ‖t^j • slice hf hu o y r (box N) η b j‖) ∧
    forecast (slice hf hu o y r (box N) η) b t = markedChart hf hu o y r (box N) η b t) ∧
  ∃ Z : ℝ, max B (max 1 L) ≤ Z ∧ wordRate b θ B L ≤ Z ∧ tailRate A Z d * |t| ≤ 1/2 ∧
    ∀ (N : ℕ) (a : Wide) (j : ℕ), ‖slice hf hu o y r (box N) η a j‖ ≤ Z^((box N).card+j)

theorem uniform (hs : AnalyticAt ℝ T₀ 0) (r : ℝ) (b θ : Wide)
    (A : Type) [Fintype A] (B L : ℝ) (d : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Window hf hu o y r η b θ A B L d t := by
  obtain ⟨C,hC,hb⟩ := uniform_slice hf hu o y r hs
  let Z := max (max B (max 1 L)) (max (wordRate b θ B L) C)
  filter_upwards [word_small b θ B L,common_price hf hu o y hs,small_tail A Z d]
    with t hw ht hh
  refine ⟨hw,fun N => ht _ _ _,Z,le_max_left ..,(le_max_left ..).trans (le_max_right ..),hh,?_⟩
  exact fun N a j => (hb N a j).trans
    (pow_le_pow_left₀ (zero_le_one.trans hC) ((le_max_right ..).trans (le_max_right ..)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
