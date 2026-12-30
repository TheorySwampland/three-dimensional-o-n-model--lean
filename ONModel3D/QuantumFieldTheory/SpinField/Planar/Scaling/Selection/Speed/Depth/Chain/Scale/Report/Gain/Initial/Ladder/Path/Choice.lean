module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Join

/-! Rearrange a common report and either one of two optional
reports. In the first step the common report is absent on the tiles
with complete input words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path

open Recovery.Letter (Sensor)
open Carrier.Tier (mix)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty B]
    [Nonempty C] {L : ℕ} (P : Sensor A 0 L) (Q : Sensor B 0 L) (U : Sensor C 0 L)

theorem common (S : Set Site) :
    Same (U.pair (mix P Q S)) (mix (U.pair P) (U.pair Q) S) :=
  same_mix _ _ (fun _ hi => (Matching.refl _).pair (matching_in P Q hi).symm)
    fun _ hi => (Matching.refl _).pair (matching_out P Q hi).symm

theorem enter (a : Law C) (S : Set Site) :
    Same ((masked U a Sᶜ).pair (mix P Q S)) (mix P (U.pair Q) S) := by
  refine same_mix _ _ (fun i hi => ?_) (fun i hi => ?_)
  · have ho : i ∉ Sᶜ := fun h => h hi
    simp only [Sensor.pair,masked_out _ _ ho]
    exact (Matching.noise_left _ a).symm.trans (matching_in P Q hi).symm
  · have ho : i ∈ Sᶜ := hi
    simp only [Sensor.pair,masked_in _ _ ho]
    exact (Matching.refl _).pair (matching_out P Q hi).symm

theorem leave (a : Law A) (S : Set Site) :
    Same (U.pair (masked P a S)) (mix (U.pair P) U S) := by
  refine same_mix _ _ (fun i hi => ?_) (fun i hi => ?_)
  · simp only [Sensor.pair,masked_in _ _ hi]
    exact Matching.refl _
  · simp only [Sensor.pair,masked_out _ _ hi]
    exact (Matching.noise _ a).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
