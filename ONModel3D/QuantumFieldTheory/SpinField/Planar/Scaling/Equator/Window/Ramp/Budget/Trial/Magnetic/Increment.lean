module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Record
import Mathlib.Tactic.Ring

/-! # Conditional likelihood when the input spins have been revealed -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {U J : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    {F : Finset Entry} {i : Entry}

def fee (X : ℝ) : Entry → Sample → ℝ
  | .inl (.inl _), _ => 0
  | .inl (.inr j), p => White.entry X j p.1
  | .inr j, p => Real.log (channel j p)

theorem fee_integrable (ν : Channel.State) (X : ℝ) (A : Finset Tag) (i : Entry) :
    Integrable (fee X i) (law ν X A) := by
  rcases i with (x | j) | j
  · exact integrable_const _
  · exact (marginal ν X A).integrable_comp_of_integrable (White.score_integrable ν X j)
  · exact log_channel_integrable ..

theorem fee_charge (ν : Channel.State) (X : ℝ)
    (ha : ∀ j : Tag, i = .inr j → j ∈ A) :
    (∫ p, fee X i p ∂law ν X A) = charge ν X i := by
  rcases i with (x | j) | j
  · exact integral_zero _ _
  · change (∫ p, White.entry X j p.1 ∂law ν X A) = ∫ q, White.entry X j q ∂White.law ν X
    exact (integral_map (μ := law ν X A) measurable_fst.aemeasurable
      (White.measurable_entry X j).aestronglyMeasurable).symm.trans
        (by rw [(marginal ν X A).map_eq])
  · refine integral_forget ν X (singleton_subset_iff.mpr (ha j rfl))
      (measurable_channel j).log ?_
    intro p q hp hb
    change Real.log (channel j p) = Real.log (channel j q)
    simp only [channel,hp,hb j (mem_singleton_self j)]

theorem density_white (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (A : Finset Tag) {j : White.Tag} (hj : j ∉ D) (hs : j.1 ∈ J) (p : Sample) :
    density ν X U J (insert j D) A p =
      density ν X U J D A p * Real.exp (White.entry X j p.1) := by
  unfold density
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have he := White.entry_on (X := X) (j := j)
    (x := (fill (U \ J) (p,η)).1) (y := p.1)
    (by simp [fill,White.fill,fillRegion,hs]) rfl
  simp only [weight,White.weight,sum_insert hj,he,Real.exp_add]
  ring

theorem density_magnetic (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D : Finset White.Tag) {j : Tag} (hj : j ∉ A) (hs : j.2.1 ⊆ J) (p : Sample) :
    density ν X U J D (insert j A) p =
      density ν X U J D A p * channel j p := by
  unfold density
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have he : channel j (fill (U \ J) (p,η)) = channel j p := by
    unfold channel Relay.trial
    rw [Relay.reading_congr (F := j.2.1) (σ := (fill (U \ J) (p,η)).1.1) (τ := p.1.1)
      (fun i hi => by simp [fill,White.fill,fillRegion,hs hi]) j.2.2]
    rfl
  simp only [weight,factor,prod_insert hj,he]
  ring

theorem score_insert (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (hi : i ∉ F) (hs : support i ⊆ F.toLeft.toLeft) (p : Sample) :
    score ν X U (insert i F) p = score ν X U F p + fee X i p := by
  rcases i with (x | j) | j
  · exact (hi (mem_toLeft.mp (mem_toLeft.mp (hs (mem_singleton_self x))))).elim
  · have h₁ : (insert (Sum.inl (.inr j)) F).toLeft.toLeft = F.toLeft.toLeft := by
      ext x
      simp
    have h₂ : (insert (Sum.inl (.inr j)) F).toLeft.toRight = insert j F.toLeft.toRight := by
      ext k
      simp
    have h₃ : (insert (Sum.inl (.inr j)) F).toRight = F.toRight := by ext k; simp
    have hj : j ∉ F.toLeft.toRight := fun h => hi (mem_toLeft.mp (mem_toRight.mp h))
    unfold score likelihood
    rw [h₁,h₂,h₃,density_white ν X U _ hj (hs (mem_singleton_self _)),
      Real.log_mul (density_pos ..).ne' (Real.exp_ne_zero _),Real.log_exp]
    rfl
  · have h₁ : (insert (Sum.inr j) F).toLeft = F.toLeft := by ext x; simp
    have h₂ : (insert (Sum.inr j) F).toRight = insert j F.toRight := by ext k; simp
    have hj : j ∉ F.toRight := fun h => hi (mem_toRight.mp h)
    unfold score likelihood
    rw [h₁,h₂,density_magnetic ν X U _ hj hs,
      Real.log_mul (density_pos ..).ne' (channel_pos ..).ne']
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
