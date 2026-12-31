module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Model.Screen
import Mathlib.Tactic.Positivity

/-! Keep the window and the actual joint law when enlarging the allowed error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open MeasureTheory StatisticalMechanics NonGaussian Filter Carrier Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine)
open Joining.Experiment (Family)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
variable {ι A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m : ℕ} {κ : ℝ} {f : Family ι A ν m}
    {l : Filter ι}

open Angle (Chart)

theorem Windows.weaken {Y : ι → Type} [∀ i, MeasurableSpace (Y i)]
    {e : ∀ i, Experiment (Word A m) (Y i)} {start j : ℕ} {d D C H : ℝ}
    (h : Windows l e start j d C) (hC : 0 ≤ C) (hH : C ≤ H) (hD : D ≤ d) :
    Windows l e start j D H := by
  intro v ℓ hℓ R hR
  filter_upwards [h v ℓ hℓ R hR] with i hi
  obtain ⟨L,b,hr,hp,hb⟩ := hi
  have he : Chart.errors j C d ℓ R ≤ Chart.errors j H D ℓ R := by
    unfold Chart.errors
    have h₀ := hC.trans hH
    gcongr
  refine ⟨L,b,hr,?_,?_⟩
  · intro a ha
    obtain ⟨B,hB⟩ := hp a ha
    refine ⟨B,fun T hT ht => ?_⟩
    obtain ⟨Z,hz,hm,hs⟩ := hB T hT ht
    exact ⟨Z,hz,hm.trans (div_le_div_of_nonneg_right he (by norm_num)),hs⟩
  intro a ha g hg M hM ht
  exact (hb a ha g hg M hM ht).trans (mul_le_mul_of_nonneg_left he (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
