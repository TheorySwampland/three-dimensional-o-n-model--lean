module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Amplitude.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event
import Mathlib.Tactic.Ring

/-! Compare the affinity on one cell of the digit table with the
integral of the two plane amplitudes on that cell. The comparison
is multiplicative, including at cells with zero mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual

open MeasureTheory UniqueCFT.Entropy
open Equator.Prior.Volume (Config haar Near cell width width_nonneg cell_close measurable_slot
  integrable slot_congr)
open Equator.Prior (flat)
open Equator.Plane (block data layer)
open Equator.Plane.Bridge (hit Row)
open Amplitude (Mirror amp continuous_amp amp_pos dens_layer dens_close rate rate_nonneg)

variable {n k : ℕ} (u v : Mirror n)

def overlap (σ : Config) := amp u (flat (layer n)) σ * amp v (flat (layer n)) σ

theorem continuous_overlap : Continuous (overlap u v) :=
  (continuous_amp _ _).mul (continuous_amp _ _)

def mass (z : Row (block k (layer n))) := UniqueCFT.Entropy.weight (data (Turn.ensemble u.law)) z

theorem mass_eq (z : Row (block k (layer n))) :
    mass u z = ∫ σ in hit z, u.law.dens (flat (layer n)) σ ∂haar :=
  Amplitude.data_real u (S := flat (layer n)) (measurableSet_cylinder z)
    fun _ _ h => slot_congr (i := z) h

theorem root_near (z : Row (block k (layer n))) {σ : Config} (h : σ ∈ hit z) :
    Near (rate u * width k) (√(mass u z))
      (√(haar.real (hit z)) * amp u (flat (layer n)) σ) := by
  have h₁ : Near (rate u * width k) (mass u z)
      (haar.real (hit z) * u.law.dens (flat (layer n)) σ) := by
    rw [mass_eq]
    refine Near.integral (Equator.Plane.Bridge.measurable_hit z)
      (integrable (u.law.continuous_dens _) haar).integrableOn fun τ hτ => ?_
    exact dens_close u (width_nonneg _) (cell_close
      ((show cell k (layer n) τ = z from hτ).trans (show cell k (layer n) σ = z from h).symm))
  have h₂ := h₁.sqrt (mul_nonneg (rate_nonneg u) (width_nonneg _))
  rwa [Real.sqrt_mul measureReal_nonneg,dens_layer,Real.sqrt_sq (amp_pos _ _ _).le] at h₂

theorem amp_near {σ τ : Config} (h : cell k (layer n) σ = cell k (layer n) τ) :
    Near (rate u * width k) (amp u (flat (layer n)) σ) (amp u (flat (layer n)) τ) := by
  have h₁ := (dens_close u (width_nonneg k) (cell_close h)).sqrt
    (mul_nonneg (rate_nonneg u) (width_nonneg k))
  rwa [dens_layer,dens_layer,Real.sqrt_sq (amp_pos _ _ _).le,Real.sqrt_sq (amp_pos _ _ _).le] at h₁

theorem affinity (z : Row (block k (layer n))) :
    Near (2*(rate u+rate v)*width k) (√(mass u z) * √(mass v z))
      (∫ σ in hit z, overlap u v σ ∂haar) := by
  rcases (hit z).eq_empty_or_nonempty with he|⟨σ,hσ⟩
  · simp [Near,mass_eq,he]
  have hn (w : Mirror n) : 0 ≤ √(haar.real (hit z)) * amp w (flat (layer n)) σ :=
    mul_nonneg (Real.sqrt_nonneg _) (amp_pos _ _ _).le
  have h₁ := (root_near u z hσ).mul (root_near v z hσ) (Real.sqrt_nonneg _) (hn _)
    (Real.sqrt_nonneg _) (hn _)
  rw [mul_mul_mul_comm,Real.mul_self_sqrt measureReal_nonneg] at h₁
  have h₂ : Near (rate u*width k + rate v*width k) (∫ τ in hit z, overlap u v τ ∂haar)
      (haar.real (hit z) * overlap u v σ) := by
    refine Near.integral (Equator.Plane.Bridge.measurable_hit z)
      (integrable (continuous_overlap u v) haar).integrableOn fun τ hτ => ?_
    have he : cell k (layer n) τ = cell k (layer n) σ :=
      (show cell k (layer n) τ = z from hτ).trans (show cell k (layer n) σ = z from hσ).symm
    exact (amp_near u he).mul (amp_near v he) (amp_pos _ _ _).le (amp_pos _ _ _).le
      (amp_pos _ _ _).le (amp_pos _ _ _).le
  rw [show 2*(rate u+rate v)*width k =
    rate u*width k + rate v*width k + (rate u*width k + rate v*width k) by ring]
  exact h₁.trans h₂.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual
end
