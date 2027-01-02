module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Factor

/-! Recover a paid chain from its length series uniformly over the input row in a real neighborhood of the stationary point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt Proper)
open Filter MeasureTheory Finset
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Transfer.RealArc (sampled shrink)
open QFTInfra.Foundation (Point)
open Start.Contact (raw)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η : Wide}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {d : ℕ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
local notation "R" => raw F o η x
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open Joint.Density (Funded weighted weighted_form)
variable {P : Type} [MeasurableSpace P]

include e

theorem tally (E : F.Quantity o (P × ℕ)) (a : Weight P)
    (Z : F.Quantity o ℕ) (hz : Z.weight = Weight.one) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ p : P, Funded E a p →
      HasSum (fun n => F.ratio.val^n * Z.form (R τ) n * E.form (R τ) (p,n))
        ((F.tally E a Z hz).form (R τ) p) := by
  let V := weighted E a Z hz
  have ht := e.first.continuousAt.tendsto
  rw [e.left] at ht
  filter_upwards [((Slot.put_limit o η).comp ht).eventually V.eval] with τ h p hp
  let Y := F.put o η.width (x τ)
  have he (n : ℕ) : V.form (R τ) (p,n) = V.map Y (η,(p,n)) * a.level η p :=
    (h η (p,n)).symm
  have hs : Summable fun n : ℕ => (1/2)^n * V.form (R τ) (p,n) := by
    refine .of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_right (‖V.map Y‖ * ‖a.level η p‖)) fun n => ?_
    rw [he,norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^n)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Table.norm_eval_le _ _) (norm_nonneg _)) (by positivity)
  have he' : HasSum (fun n : ℕ => (1/2)^n * V.form (R τ) (p,n))
      ((F.tally E a Z hz).form (R τ) p) := by
    change HasSum _ (∫ n : ℕ, (1/2)^n * V.form (R τ) (p,n) ∂Measure.count)
    rw [count_series hs.hasSum]
    exact hs.hasSum
  exact he'.congr_fun fun n => (weighted_form E a Z hz hp n (R τ)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
