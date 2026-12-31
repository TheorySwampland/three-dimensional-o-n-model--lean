module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior.Read

/-! Gibbs updates of the recorded angles are determined by the
pinned angles and the complete report. Only a one-cell collar is
needed beyond the resampled cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

open StatisticalMechanics NonGaussian Carrier
open LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Construction.Mesh.Root
open Block (index region tile collar)
open Recovery.Letter (Word Sensor)
open Shield.Raw (Evidence Weight)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Λ T : Finset Site} {R L : ℕ} {P : Sensor A 0 L}

open Stress.Fixed.Construction.Posterior (conditioned_local)
local notation "Check" => Stress.Fixed.Gap.Report.Test

def Covers (L : ℕ) (Λ T : Finset Site) : Prop := region 0 L (collar T) ⊆ Λ

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem record_replace (x : Word A R) {σ τ η : Ω}
    (hs : (evidence A R L Λ T).same (record Λ (x,σ)) (record Λ (x,τ)))
    (he : ∀ w, index 0 L w ∉ T → η w = τ w) :
    record Λ (x,overwrite 0 L T η σ) = record Λ (x,η) := by
  refine Prod.ext (funext fun j => ?_) rfl
  change (if index 0 L j.val ∈ T then η j.val else σ j.val) = η j.val
  by_cases hj : index 0 L j.val ∈ T
  · rw [ite_eq_left hj]
  rw [ite_eq_right hj,he _ hj]
  exact hs.raw j (Finset.mem_sdiff.mpr ⟨j.property,fun h => hj (Block.mem_region.mp h)⟩)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem patch_measurable (L : ℕ) (T : Finset Site) (σ : Ω) :
    Measurable (fun τ => overwrite 0 L T τ σ) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : index 0 L i ∈ T
  · simpa only [overwrite,ite_eq_left hi] using! measurable_pi_apply (X := fun _ : Site => Spin 2) i
  simp only [overwrite,ite_eq_right hi]
  exact measurable_const

omit [MeasurableSingletonClass A] in
theorem row_mean (hc : Covers L Λ T) (x : Word A R) {σ τ : Ω}
    (hs : (evidence A R L Λ T).same (record Λ (x,σ)) (record Λ (x,τ)))
    {F : Tape A R Λ → ℝ} {B : ℝ} (hf : Check F B) :
    (∫ y, F y ∂row P Λ T (x,σ)) = ∫ y, F y ∂row P Λ T (x,τ) := by
  let G (η : Ω) := F (record Λ (x,overwrite 0 L T η σ))
  have hr : Measurable (fun η => record Λ (x,η)) := (record_measurable _).comp measurable_prodMk_left
  have hg : Check G B := hf.comp (hr.comp (patch_measurable L T σ))
  have hd : DependsOn G (region 0 L T : Set Site) := by
    intro η ξ he
    have : overwrite 0 L T η σ = overwrite 0 L T ξ σ := by
      funext i
      by_cases hi : index 0 L i ∈ T
      · simp only [overwrite,ite_eq_left hi,he i (Block.mem_region.mpr hi)]
      simp only [overwrite,ite_eq_right hi]
    unfold G
    rw [this]
  have he (ρ : Ω) (hρ : (evidence A R L Λ T).same (record Λ (x,σ)) (record Λ (x,ρ))) :
      (∫ y, F y ∂row P Λ T (x,ρ)) = ∫ η, G η ∂(resample P x T ρ).toMeasure := by
    change (∫ y, F y ∂(resample P x T ρ).toMeasure.map (fun η => record Λ (x,η))) = _
    rw [integral_map hr.aemeasurable hf.1.aestronglyMeasurable]
    exact integral_congr_ae (resample_fixed.mono fun η hη =>
      congrArg F (record_replace x hρ hη).symm)
  rw [he σ (Evidence.self ..),he τ hs]
  refine conditioned_local (P.code x) (P.measurable_code x) 0 (Block.boundary 0 L T)
    (fun w hw => ?_) (fun j => (P.local_code x j).dichotomy 0 T) hg hd
  exact hs.raw ⟨w,hc hw⟩ (Finset.mem_sdiff.mpr ⟨hc hw,fun hh =>
    (Block.mem_collar.mp (Block.mem_region.mp hw)).1 (Block.mem_region.mp hh)⟩)

omit [MeasurableSingletonClass A] in
theorem row_eq (hc : Covers L Λ T) {x y : Word A R × Ω}
    (hs : (evidence A R L Λ T).same (record Λ x) (record Λ y)) :
    row P Λ T x = row P Λ T y := by
  rcases x with ⟨x,σ⟩
  rcases y with ⟨y,τ⟩
  obtain rfl : x = y := hs.atom
  refine Measure.ext fun s h => (measureReal_eq_measureReal_iff).mp ?_
  rw [← integral_indicator_one h,← integral_indicator_one h]
  exact row_mean hc x hs ⟨measurable_const.indicator h,fun a => by
    by_cases ha : a ∈ s <;> simp [ha]⟩ (B := 1)

theorem update_eq (hc : Covers L Λ T) (q : Word A R × Ω) :
    update P R Λ T (record Λ q) = row P Λ T q :=
  row_eq (x := setup (record Λ q)) hc (by rw [record_setup]; exact Evidence.self ..)

theorem update_same (hc : Covers L Λ T) {x y : Tape A R Λ}
    (h : (evidence A R L Λ T).same x y) : update P R Λ T x = update P R Λ T y :=
  row_eq (x := setup x) (y := setup y) hc (by rwa [record_setup,record_setup])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior
end
