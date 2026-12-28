module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Variational

/-! Direct evaluation of the variational cost in a finite free
volume. This uses its actual Gibbs density, up to and including
sites on the free boundary. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.FixedCenter.Five
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open StatisticalMechanics.LayerBridge.Capacity (splice)
open Ramp.White (Tag Sample On)
open Channel (Data)

variable {K : Type} [Fintype K] {Λ S : Finset Site} {X β : ℝ}
    {A : Channel ↥Λ K} {D : Finset Tag}

omit [Fintype K] in
theorem pin_eq {F : Data ↥Λ K → ℝ} (hf : UsesPins (observedSites Λ S) F)
    {p q : Data ↥Λ K} (hp : ∀ i : ↥Λ, i.val ∈ S → p.1 i = q.1 i) (hy : p.2 = q.2) :
    F p = F q := by
  have hs : splice (observedSites Λ S) q.1 p.1 = q.1 := by
    funext i
    by_cases hi : i.val ∈ S
    · simp [splice,hi,hp i hi]
    simp [splice,hi]
  exact (hf p.1 q.1 p.2).trans (by rw [hs,hy])

namespace Layout

variable (l : Layout A X D) (σ₀ : SpinConfiguration 2) (hβ : 0 ≤ β)
local notation "T" => observedSites Λ S
local notation "G" => freeGraph hβ Λ

include hβ in
theorem integral_project {F : Data ↥Λ K → ℝ} (hm : Measurable F) (hf : UsesPins T F) :
    (∫ p, F (l.project p) ∂Ramp.White.law (volumeLaw β Λ 0 σ₀) X) =
      ∫ p, F p ∂(A.joint G T).toMeasure := by
  have h := congrArg (fun ρ => ∫ t : ℝ, id t ∂ρ) (l.projected_law σ₀ hβ hm hf)
  rw [integral_map (hm.comp l.project_meas).aemeasurable measurable_id.aestronglyMeasurable,
    integral_map hm.aemeasurable measurable_id.aestronglyMeasurable] at h
  exact h

theorem pull_pins (hs : S ⊆ Λ) {F : Sample → ℝ} (hf : On S D F) :
    UsesPins T (F ∘ l.write) := by
  intro ξ η y
  refine hf _ _ (fun i hi => ?_) (fun j hj => ?_)
  · simp [write,fillRegion,hs hi,splice,hi]
  rfl

theorem push_pins {F : Data ↥Λ K → ℝ} (hf : UsesPins T F) :
    On S D (F ∘ l.project) := by
  intro p q hp hq
  exact pin_eq hf (fun i hi => hp i.val hi) (l.project_eq hq)

include hβ in
theorem formula (hs : S ⊆ Λ) {F : Sample → ℝ} (hm : Measurable F) (hf : On S D F) :
    (∫ p, F p ∂Ramp.White.law (volumeLaw β Λ 0 σ₀) X) =
      ∫ p, F p * Real.exp (A.logRatio G T (l.project p)) ∂Ramp.White.base := by
  let f := F ∘ l.write
  have he (p) : f (l.project p) = F p := l.write_project hs hf p
  have hfm : Measurable f := hm.comp l.write_meas
  have hu : UsesPins T f := l.pull_pins hs hf
  have ha := l.integral_project σ₀ hβ hfm hu
  simp_rw [he] at ha
  rw [ha, A.reference, integral_withDensity_eq_integral_toReal_smul
    (A.ratio_meas G T).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hh := integral_map (μ := Ramp.White.base) l.project_meas.aemeasurable
    ((A.ratio_meas G T).mul hfm).aestronglyMeasurable
  rw [l.base_preserving.map_eq] at hh
  simp only [ENNReal.toReal_ofReal (A.ratio_pos ..).le,smul_eq_mul]
  refine hh.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
  dsimp only [Pi.mul_apply]
  rw [he,Channel.logRatio,Real.exp_log (A.ratio_pos ..),mul_comm]

include hβ in
theorem density (hs : S ⊆ Λ) :
    Ramp.Dual.Density Ramp.White.same Ramp.White.base (Ramp.White.law (volumeLaw β Λ 0 σ₀) X)
      (Ramp.White.labels S D) (A.logRatio G T ∘ l.project) where
  meas := (A.logRatio_meas G T).comp l.project_meas
  use := Ramp.White.on_iff.mp (l.push_pins (A.logRatio_pins G T))
  finite := l.log_integrable G T _
  formula _ hm hf := l.formula σ₀ hβ hs hm (Ramp.White.on_iff.mpr hf)

include hβ in
theorem cost (hs : S ⊆ Λ) :
    Ramp.Dual.cost Ramp.White.same Ramp.White.base (Ramp.White.law (volumeLaw β Λ 0 σ₀) X)
      (Ramp.White.labels S D) =
      ∫ p, A.logRatio G T (l.project p) ∂Ramp.White.law (volumeLaw β Λ 0 σ₀) X :=
  (l.density σ₀ hβ hs).compute

end Layout

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
