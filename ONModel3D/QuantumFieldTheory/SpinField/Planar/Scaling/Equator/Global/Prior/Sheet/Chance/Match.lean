module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Information
import Mathlib.Tactic.Linarith

/-! The marginal density of the free cube agrees almost surely with the
density of the observed table without white readings. Both reproduce the
same law on the finite set of spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open NonGaussian (betaChi)
open Plane (sample)
open Volume
open Window
open Window.Ramp.White (Sample labels)
open Window.Ramp.Budget.Centered (Reading reading logDensity Reads odds)
open scoped ENNReal

variable {n : ℕ} {K : Finset Site} {X : ℝ}

theorem dens_reading (hK : K ⊆ box n) (X : ℝ) :
    Reading (sample n) X (labels K ∅) (fun p => Real.log ((cube n).dens K p.1)) := by
  have hm := (continuous_read (N := 2) K).measurable
  have hs := Window.Ramp.White.spin_law X (sample n)
  refine ⟨((cube n).continuous_log K).measurable.comp measurable_fst,
    Window.Ramp.White.on_iff.mp fun x y ht _ =>
      congrArg Real.log ((cube n).dens_depends K fun i hi => ht i hi),
    hs.integrable_comp_of_integrable (integrable ((cube n).continuous_log K) _),?_⟩
  intro t ht hu
  let σ : Config := PhaseDiagram.XY.aligned
  let sectionMap := fun η : Pattern 2 K => (fillRegion K σ η,(0 : Window.Ramp.White.Tag → Window.Ramp.Channel.Vector))
  let s := t ∘ sectionMap
  have hms : Measurable s := ht.comp ((continuous_fill K σ).measurable.prodMk measurable_const)
  have he (p : Sample) : t p = s (read K p.1) := by
    apply hu
    intro i hi
    have hi' : i ∈ Window.Ramp.truth K := by simpa [labels] using hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
    simp [Window.Ramp.White.same,sectionMap,fillRegion,hx]
    rfl
  have hd (p : Sample) : odds (Real.log ((cube n).dens K p.1)) =
      ENNReal.ofReal ((cube n).table K (read K p.1)) := by
    rw [odds,Real.exp_log ((cube n).dens_pos K _),Weight.table_read]
  have hw : Measurable fun η => ENNReal.ofReal ((cube n).table K η) :=
    ((cube n).continuous_table K).measurable.ennreal_ofReal
  simp only [he,hd]
  calc
    _ = ∫⁻ τ, s (read K τ) ∂(sample n).toMeasure :=
      hs.lintegral_comp (hms.comp hm)
    _ = ∫⁻ η, s η ∂((sample n).toMeasure.map (read K)) := (lintegral_map hms hm).symm
    _ = ∫⁻ η, ENNReal.ofReal ((cube n).table K η) * s η ∂reference 2 K := by
      rw [(cube_fits hK).marginal]
      exact lintegral_withDensity_eq_lintegral_mul _ hw hms
    _ = ∫⁻ η, s η * ENNReal.ofReal ((cube n).table K η) ∂reference 2 K :=
      lintegral_congr fun η => mul_comm _ _
    _ = _ := ((Window.Ramp.White.base_read K).lintegral_comp (hms.mul hw)).symm

private theorem balance {x : ℝ} (h : Real.exp x + Real.exp (-x) - 2 = 0) : x = 0 := by
  have hp := Real.exp_pos x
  rw [Real.exp_neg] at h
  have h₁ : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have h₂ : (Real.exp x - 1)^2 = 0 := by nlinarith
  exact Real.exp_eq_one_iff x |>.mp (by linarith [pow_eq_zero_iff (two_ne_zero) |>.mp h₂])

theorem Reading_unique {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Finset Window.Ramp.Label} {f g : Sample → ℝ} (hf : Reading ν X A f)
    (hg : Reading ν X A g) : ∀ᵐ p ∂Window.Ramp.White.law ν X, f p = g p := by
  have hone : (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp 0) := by simp
  have h₁ := Window.Ramp.Dual.exp_of_lintegral (hf.meas.sub hg.meas)
    ((hf.transfer hg (Subset.refl A)).trans hone)
  have h₂ := Window.Ramp.Dual.exp_of_lintegral (hg.meas.sub hf.meas)
    ((hg.transfer hf (Subset.refl A)).trans hone)
  have h₀ (p) : 0 ≤ Real.exp (f p - g p) + Real.exp (g p - f p) - 2 := by
    linarith [Real.add_one_le_exp (f p - g p),Real.add_one_le_exp (g p - f p)]
  have i₁ : Integrable (fun p => Real.exp (f p - g p)) (Window.Ramp.White.law ν X) := h₁.1
  have i₂ : Integrable (fun p => Real.exp (g p - f p)) (Window.Ramp.White.law ν X) := h₂.1
  have hs : Integrable (fun p => Real.exp (f p - g p) + Real.exp (g p - f p))
      (Window.Ramp.White.law ν X) := i₁.add i₂
  have hz : (∫ p, Real.exp (f p - g p) + Real.exp (g p - f p) - 2
      ∂Window.Ramp.White.law ν X) = 0 := by
    have e₁ : (∫ p, Real.exp (f p - g p) ∂Window.Ramp.White.law ν X) = 1 :=
      h₁.2.trans Real.exp_zero
    have e₂ : (∫ p, Real.exp (g p - f p) ∂Window.Ramp.White.law ν X) = 1 :=
      h₂.2.trans Real.exp_zero
    rw [integral_sub hs (integrable_const _),integral_add i₁ i₂,e₁,e₂,integral_const,
      probReal_univ,one_smul]
    norm_num
  have ha := (integral_eq_zero_iff_of_nonneg h₀ (hs.sub (integrable_const _))).mp hz
  filter_upwards [ha] with p hp
  have h : Real.exp (f p - g p) + Real.exp (-(f p - g p)) - 2 = 0 := by
    rw [neg_sub]
    exact hp
  linarith [balance h]

/-- Agreement on one set inside a window. -/
theorem dens_match {U : Finset Site} (hU : ResamplesWindow betaChi U (sample n)) (hK : K ⊆ U)
    (hn : U ⊆ box n) (X : ℝ) : ∀ᵐ p ∂Window.Ramp.White.law (sample n) X,
      logDensity (sample n) X U K ∅ p = Real.log ((cube n).dens K p.1) :=
  Reading_unique (reading X hU hK (by simp)) (dens_reading (hK.trans hn) X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
